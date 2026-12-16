/- Reading edition
Expresses box sums over coordinate images as iterated combinations, computes Gram pairings
of mixed lift sums via set intersections, and derives lattice and equivariance identities
for subspace lift sums.
-/

module

public import P.PrimeCoordinates.L.LevelFunctionsAndMixedDigitLiftsPart2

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

theorem pairIndexImage_disjoint {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (pairIndexImage q ι s) (pairIndexImage q ι t) :=
  (Finset.disjoint_image (digitIndex_comp_injective q ι)).2 h

theorem tripleForm_dependsOn_image {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (tripleForm q ι a) (pairIndexImage q ι s : Set CoordSlot) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [coord2]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem pair_index_mutual_dependence {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) :
    determinedBy Z (restrictTo I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ e => funext fun n => e n n.2

theorem copySupport_top (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).top W = partitionValue W (restrictTo I) := rfl

theorem copySupport_neg2 (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).neg2 W = indexElement W I :=
  one_smul _ _

theorem copySupport_on_iff2 {I : Finset CoordSlot} {y : W.M.F} : (SignedDigitExpansion.copySupport I).On2 y ↔ SupportedOn I y := by
  show SupportedOn I ((1 : RenamingGroup)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem renaming_fixes_partition_and_index {γ : RenamingGroup} {I : Finset CoordSlot} (h : Renaming γ.1 I) :
    γ • partitionValue W (restrictTo I) = partitionValue W (restrictTo I) ∧ γ • indexElement W I = indexElement W I :=
  ⟨(SignedDigitExpansion.decomposition_eq ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (PartitionPath.F Y)) h.agreeOn_move.1),
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨γ, I⟩) (B' := SignedDigitExpansion.copySupport I) h.agreeOn_move.2).trans (one_smul _ _)⟩

theorem rho_smul_eval_tripleForm {x : LevelFunction W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {a : LevelVector p j}
    (ha : Uniform2 (tripleForm _ ι a)) : rho2 _ ι g • x (tripleForm _ ι a) = x (tripleForm _ ι (g.1 a)) := by
  rw [hx _ _ ha, rho_apply_linear_form ι (twice_last_radius_le_twice_total p j)]

theorem nondegenerate_tripleForm_survives (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : Uniform2 (tripleForm _ ι (survives g l)) :=
  (nondegenerate_family_iff.1 (nondegenerate_of_independent_mod_p ι (fun _ : Unit => survives g l)
    (linearIndependent_unique_iff.2 (reduce_basis_image_ne_zero g l)))).1 ()

theorem coordinateExpansion_top (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) :
    (coordinateExpansion ι g l).top W = partitionValue W (tripleForm _ ι (survives g l)) := by
  have hc := singleton_copySupport_is_coord (twice_last_radius_le_twice_total p j) (ι l)
  rw [SignedDigitExpansion.decomposition_eq]; show rho2 _ ι g • partitionValue W (restrictTo {digitIndex (p ^ (j + 1)) (ι l)}) = _
  rw [(copySupport_top (W := W) _).symm.trans (SignedDigitExpansion.Is.top hc), smul_partitionElement _ (SignedDigitExpansion.Is.compare_of_coordinate_dependence hc),
    ← linear_form_single_one, rho_apply_linear_form ι (twice_last_radius_le_twice_total p j)]

private theorem box_image_eq_foldr_of_nodup {K : Type} [Field K] {W : EquivariantModel K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → partitionValue W (restrictTo (L.toFinset.image fun l => digitIndex q (ι l))) =
      (L.map fun l => partitionValue W (restrictTo {digitIndex q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← partitionElement_const (W := W) ()]
    exact partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({digitIndex q (ι a)} : Finset CoordSlot) (L.toFinset.image fun l => digitIndex q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (digitIndex_comp_injective q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, partitionElement_disjoint_union hd,
      box_image_eq_foldr_of_nodup q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem partitionElement_image_eq_boxSum (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    partitionValue W (restrictTo (pairIndexImage q ι s)) = coneSum s fun l => partitionValue W (restrictTo {digitIndex q (ι l)}) := by
  have := box_image_eq_foldr_of_nodup (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem rho_smul_partitionElement_eq_boxSum (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) :
    rho2 _ ι g • partitionValue W (restrictTo (pairIndexImage (p ^ (j + 1)) ι s)) = coneSum s fun l => partitionValue W (tripleForm _ ι (survives g l)) := by
  rw [partitionElement_image_eq_boxSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun l _ => by rw [← coordinateExpansion_top, SignedDigitExpansion.decomposition_eq]; rfl

theorem initialCoordSet_partition_eq_boxSum (ι : ℕ ↪ ℕ) {g : LinearGroup p j} {d : ℕ} (hg : finitaryLinearGroup.Support2 g d) :
    partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) ι d)) =
      coneSum (Finset.range d) fun l => partitionValue W (tripleForm _ ι (survives g l)) := by
  rw [← (renaming_fixes_partition_and_index (W := W) (rho_renaming_of_supportedOn ι (twice_last_radius_le_twice_total p j) hg)).1]
  exact rho_smul_partitionElement_eq_boxSum ι g (Finset.range d)

theorem signedCoordinateSum_indicator (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    weightedBoxSum W ι g β = coneSum s fun l => partitionValue W (tripleForm _ ι (survives g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [weightedBoxSum, e]
  refine finsetBoxSum_congr fun l hl => ?_
  rw [hβ, ite_eq_left hl, coordinateExpansion_top]
  simp [level2]
  rw [Real.toNNReal_of_nonpos (by norm_num), MetricCone.zero_smul2, box_zero]

variable [W.IsDense]

theorem fixed_polar_compat_partitionElement {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) {x : W.M.F}
    (hx : InFixedPolar x ∧ Invariant2 E x) : PolarFixedPair E x (partitionValue W E) := by
  obtain ⟨_, -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  have htop : SignedDigitExpansion.top W B = partitionValue W E := SignedDigitExpansion.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (SignedDigitExpansion.outputNode B).1, ?_, hx.2, htop ▸ partitionElement_fixedByStabilizer (SignedDigitExpansion.Is.compare_of_coordinate_dependence hB)⟩
  simpa using (polar_box_smul_opposites (SignedDigitExpansion.of_equiv2 B) ⟨(SignedDigitExpansion.outputNode B).1, (SignedDigitExpansion.on_top B).1.finitely_supported⟩
    ⟨(SignedDigitExpansion.outputNode B).2, (SignedDigitExpansion.on_top B).2.finitely_supported⟩ hx.1 (SignedDigitExpansion.cancelsOnSteps_of_on (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : SampleDomain → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem nondegenerate_reduction (hL : Uniform2 L) : Uniform2 (reduce2 p j ∘ L) := by
  convert hL.comp (uniform_fibers_surjective_add_hom (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem pointToModel_pair_compat (hL : Uniform2 L) : PolarFixedPair L (point2 G c L) (point2 G c' L) := by
  have hf := point_to_model_spec h hG (c := True) hL
  have hg := point_to_model_spec h hG (c := False) hL
  have hb := (hG.prepend_up_gram_and_nonpositive h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : PolarFixedPair L (prependDigit G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold point2; split_ifs
  exacts [polarFixedPair_self hf.1 hf.2, hd, hd.symm, polarFixedPair_self hg.1 hg.2]

theorem gram_pointToModel_pair (hL : Uniform2 L) :
    pairing2 (point2 G c L) (point2 G c' L) = j * dyadicScale η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.prepend_up_gram_and_nonpositive h hL).1
  unfold point2; split_ifs <;> simp_all [inner_self, inner_comm (G.up _ _), (hG.prepend_digit_mass_and_norm_sq h hL).2,
    hG.norm_sq_eq_weighted_step_sum h (nondegenerate_reduction hL)] <;> ring

theorem gram_pointToModel_partition (hL : Uniform2 L) :
    pairing2 (point2 G c L) (partitionValue W L) = j * dyadicScale η + if c then Real.log p else 0 := by
  unfold point2; split_ifs
  · rw [inner_comm, (hG.prepend_digit_mass_and_norm_sq h hL).1, add_comm]
  · rw [inner_comm, (hG.up_properties h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_range_add_indicator {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem boxSum_pointToModel_polar_and_fixed (g : LinearGroup p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (survives g i).support ⊆ t) :
    InFixedPolar (coneSum s fun i => point2 G (c i) (evenLinearForm (survives g i))) ∧
      Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum s fun i => point2 G (c i) (evenLinearForm (survives g i))) := by
  have hm := fun i => point_to_model_spec h hG (c := c i) (generator_form_nondegenerate g i)
  refine ⟨(finsetBoxSum_polarFixed_of_indep (generator_forms_independent g s)
    fun i _ => polarFixedPair_self (hm i).1 (hm i).2).1, ?_⟩
  exact (fixed_set_closed_subcone _).1.coneSum fun i hi =>
    (hm i).2.mono (pair_index_mutual_dependence (tripleForm_dependsOn_image evenEmbedding (ht i hi)))

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem opposite_pairs_eq_mixed_lift_one_empty (G : LevelFunction W j) (d : ℕ) : truncatedSum G d = mixedLiftSum G 1 ∅ d :=
  finsetBoxSum_congr fun l _ => by simp

private theorem gram_mixed_lift_sum_eq (g : LinearGroup p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    pairing2 (mixedLiftSum G g s d) (mixedLiftSum G g s' d) = d * (j * dyadicScale η) + (s ∩ s').card * Real.log p := by
  rw [generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, (finsetBoxSum_polarFixed_of_indep (generator_forms_independent g _)
      fun i _ => pointToModel_pair_compat h hG (c := i ∈ s) (c' := i ∈ s') (generator_form_nondegenerate g i)).2.1,
    ← sum_range_add_indicator (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gram_pointToModel_pair h hG (generator_form_nondegenerate g i)]
  simp [Finset.mem_inter]

theorem MixedLift.hasOppositePairs_eq_of_supported {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) : truncatedSum G d = mixedLiftSum G g ∅ d := by
  rw [opposite_pairs_eq_mixed_lift_one_empty, ← submodule_value_eq_generator_sum h hG (adapted_basis_empty (one_supported_in_range d)), submodule_value_eq_generator_sum h hG (adapted_basis_empty hg)]

theorem submoduleValue_bot : subspaceLiftSum G ⊥ d = truncatedSum G d :=
  (submodule_value_eq_generator_sum h hG (adapted_basis_empty (one_supported_in_range d))).trans (opposite_pairs_eq_mixed_lift_one_empty G d).symm

theorem submoduleValue_succ (hB : baseSubmodule ≤ firstCoordsSubmodule p d) :
    subspaceLiftSum G baseSubmodule (d + 1) = subspaceLiftSum G baseSubmodule d ⊞₂ G.up (j + 1) (evenLinearForm (basisVector d)) := by
  obtain ⟨g, s, hA⟩ := exists_adapted_basis hB
  rw [submodule_value_eq_generator_sum h hG (hA.mono (Nat.le_succ d)), submodule_value_eq_generator_sum h hG hA, generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, Finset.range_add_one,
    (generator_mixed_lift_family h hG g (insert d (Finset.range d)) (· ∈ s)).insert2 (by simp), box_comm]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [mixed_lift_of_false G hd, show survives g d = basisVector d from hA.1.1 d le_rfl]

theorem submoduleValue_polar_fixed_gram_nonneg (hB : baseSubmodule ≤ firstCoordsSubmodule p d) :
    InFixedPolar (subspaceLiftSum G baseSubmodule d) ∧ Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (subspaceLiftSum G baseSubmodule d) ∧
      ∀ u, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (subspaceLiftSum G baseSubmodule d) u := by
  obtain ⟨g, s, hA⟩ := exists_adapted_basis hB
  rw [submodule_value_eq_generator_sum h hG hA, generator_sum_eq_mixed_lift_sum]
  obtain ⟨hN, hRangeSpec⟩ := boxSum_pointToModel_polar_and_fixed h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, hRangeSpec, fun u hu => ?_⟩
  rw [inner_comm]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_inner_le_inner_finset_box_sum u _ _)
  rw [inner_comm]
  exact gram_nonneg_of_le_self (mixed_lift_symmetric h hG) (dyadic_indicator_sum_le_four_mul_sq h hG id) (generator_form_nondegenerate g i) hu

theorem rho_smul_submoduleValue (hB : baseSubmodule ≤ firstCoordsSubmodule p d) {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d)
    (hB' : ∀ a, reduceCoeffs a ∈ baseSubmodule ↔ reduceCoeffs (g.1 a) ∈ otherSubmodule) : rho2 _ evenEmbedding g • subspaceLiftSum G baseSubmodule d = subspaceLiftSum G otherSubmodule d := by
  obtain ⟨g₀, s, hA⟩ := exists_adapted_basis hB
  rw [submodule_value_eq_generator_sum h hG hA, submodule_value_eq_generator_sum h hG (hA.move hg hB'), generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => rho_smul_eval_tripleForm (mixed_lift_symmetric h hG).eqv evenEmbedding g (generator_form_nondegenerate g₀ i)

theorem submoduleValue_gram_and_sup_inf (hB : baseSubmodule ≤ firstCoordsSubmodule p d) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d) : pairing2 (subspaceLiftSum G baseSubmodule d) (subspaceLiftSum G otherSubmodule d) =
    d * (j * dyadicScale η) + Module.finrank (ZMod p) (baseSubmodule ⊓ otherSubmodule : Submodule (ZMod p) (CoordSpace p)) * Real.log p ∧
    subspaceLiftSum G baseSubmodule d ⊞₂ subspaceLiftSum G otherSubmodule d = subspaceLiftSum G (baseSubmodule ⊔ otherSubmodule) d ⊞₂ subspaceLiftSum G (baseSubmodule ⊓ otherSubmodule) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := exists_common_adapted_basis hB hB'
  rw [submodule_value_eq_generator_sum h hG h1, submodule_value_eq_generator_sum h hG h2, submodule_value_eq_generator_sum h hG h3, submodule_value_eq_generator_sum h hG h4, h4.finrank_eq_card2]
  refine ⟨gram_mixed_lift_sum_eq h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (finsetBoxSum_polarFixed_of_indep (generator_forms_independent g (.range d))
    fun i _ => pointToModel_pair_compat h hG (c := i ∈ s) (c' := i ∈ s') (generator_form_nondegenerate g i)).2.2
  simp only [generator_sum_eq_mixed_lift_sum]
  rw [P, P]
  refine finsetBoxSum_congr fun i _ => ?_
  unfold point2
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, box_comm]

theorem MixedLift.gram_submoduleValue_partition (hB : baseSubmodule ≤ firstCoordsSubmodule p d) :
    pairing2 (subspaceLiftSum G baseSubmodule d) (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) = pairing2 (subspaceLiftSum G baseSubmodule d) (fullLiftSum G d) := by
  obtain ⟨g, s, hA⟩ := exists_adapted_basis hB
  rw [show fullLiftSum G d = subspaceLiftSum G (firstCoordsSubmodule p d) d from rfl, submodule_value_eq_generator_sum h hG hA, submodule_value_eq_generator_sum h hG (adapted_basis_range hA.1),
    gram_mixed_lift_sum_eq h hG g hA.2.1, initialCoordSet_partition_eq_boxSum evenEmbedding hA.1, generator_sum_eq_mixed_lift_sum,
    (finsetBoxSum_polarFixed_of_indep (generator_forms_independent g _) fun i _ =>
      fixed_polar_compat_partitionElement (generator_form_nondegenerate g i) (point_to_model_spec h hG (generator_form_nondegenerate g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← sum_range_add_indicator hA.2.1]
  exact Finset.sum_congr rfl fun i _ => gram_pointToModel_partition h hG (generator_form_nondegenerate g i)

theorem gram_submoduleValue_up (hB : baseSubmodule ≤ firstCoordsSubmodule p d) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0)
    (hSupportSubset5 : a.support ⊆ Finset.range d) : pairing2 (subspaceLiftSum G baseSubmodule d) (G.up (j + 1) (evenLinearForm a)) = j * dyadicScale η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_with_vector hB ha hSupportSubset5
  rw [submodule_value_eq_generator_sum h hG hA, generator_sum_eq_mixed_lift_sum, ← hga, ← mixed_lift_of_false G (Finset.notMem_empty i),
    (finsetBoxSum_box_single_of_indep (generator_forms_independent g _)
      (fun k _ => point_to_model_spec h hG (generator_form_nondegenerate g k)) (Finset.mem_range.2 hi)
      (pointToModel_pair_compat h hG (generator_form_nondegenerate g i))).1,
    gram_pointToModel_pair h hG (generator_form_nondegenerate g i)]
  simp

theorem MixedLift.gram_partition_up {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hSupportSubset5 : a.support ⊆ Finset.range d) :
    pairing2 (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) (G.up (j + 1) (evenLinearForm a)) = j * dyadicScale η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_with_vector (baseSubmodule := ⊥) bot_le ha hSupportSubset5
  have hD := fun k => fixed_polar_compat_partitionElement (generator_form_nondegenerate g k) (point_to_model_spec h hG (c := False) (generator_form_nondegenerate g k))
  have hU := hG.up_properties h j.le_succ
  rw [initialCoordSet_partition_eq_boxSum evenEmbedding hA.1, ← hga,
    (finsetBoxSum_box_single_of_indep (generator_forms_independent g _)
      (fun k _ => ⟨(hD k).polarPrime, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (fixed_polar_compat_partitionElement (generator_form_nondegenerate g i) ⟨hU.1.outputNode _ (generator_form_nondegenerate g i), hU.1.eqv.perm_apply_eq_of_fixes_torsion (generator_form_nondegenerate g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (generator_form_nondegenerate g i)

theorem prepend_add_opposite_eq_span {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) (hSupportSubset5 : a.support ⊆ Finset.range d) :
    prependDigit G (evenLinearForm a) ⊞₂ truncatedSum G d = subspaceLiftSum G (Submodule.span (ZMod p) {reduceCoeffs a}) d ⊞₂ G.up (j + 1) (evenLinearForm a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_with_vector (baseSubmodule := ⊥) bot_le ha hSupportSubset5
  have hA1 := adapted_basis_singleton hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (finsetBoxSum_box_single_of_indep
    (x := fun k => point2 G (k ∈ s) (evenLinearForm (survives g k))) (generator_forms_independent g _)
    (fun k _ => point_to_model_spec h hG (generator_form_nondegenerate g k)) (Finset.mem_range.2 hi)
    (pointToModel_pair_compat h hG (c := i ∈ s) (c' := c) (generator_form_nondegenerate g i))).2
  rw [submodule_value_eq_generator_sum h hG hA1, hasOppositePairs_eq_of_supported h hG hA.1, generator_sum_eq_mixed_lift_sum, generator_sum_eq_mixed_lift_sum, box_comm (prependDigit G _), ← hga,
    ← mixed_lift_of_true G (Finset.mem_singleton_self i), ← mixed_lift_of_false G (Finset.notMem_empty i), P, P]
  refine finsetBoxSum_congr fun k _ => ?_
  unfold point2
  by_cases hk : k = i
  · subst hk; simp [box_comm]
  · simp [hk]

end AuxiliaryTheory.PrimeCoordinates
