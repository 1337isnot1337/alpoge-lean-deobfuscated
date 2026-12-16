/- Reading edition
Expresses partition elements over images of index sets as iterated box sums and computes
gram pairings of mixed and subspace lift sums as d·j·scale plus intersection dimension
times log p.
-/

module

public import P.AuxiliaryBounds.M.MixedLiftSumsAndBasisInvariance

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (Is outputNode on_top top decomposition_eq)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is (compare_of_coordinate_dependence top)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (FixedByFiniteCoordStabilizer exists_nondegenerate_indep indicator2 singleton_copySupport_is_coord partitionElement_disjoint_union nondegenerate_of_independent_mod_p)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift (PolarFixedPair polarFixedPair_self one_supported_in_range finsetBoxSum_polarFixed_of_indep finsetBoxSum_box_single_of_indep)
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift
open _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift

abbrev digitIndices (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CoordSlot := s.image fun l => digitIndex q (ι l)

theorem digitIndex_injective (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => digitIndex q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem disjoint_digit_indices {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (digitIndices q ι s) (digitIndices q ι t) :=
  (Finset.disjoint_image (digitIndex_injective q ι)).2 h

theorem triple_form_depends_on_digit_indices {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (tripleForm q ι a) (digitIndices q ι s : Set CoordSlot) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [coord2]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem pair_index_mutual_dependence {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot)) :
    determinedBy Z (restrictTo I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem restrict_dependsOn (I : Finset CoordSlot) : DependsOn (restrictTo I) (I : Set CoordSlot) :=
  fun _ _ e => funext fun n => e n n.2

theorem copy_support_top (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).top W = partitionValue W (restrictTo I) := rfl

theorem copy_support_neg (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).neg2 W = indexElement W I :=
  one_smul _ _

theorem copy_support_on_iff_supported_on {I : Finset CoordSlot} {y : W.M.F} : (SignedDigitExpansion.copySupport I).DependsOnlyOn y ↔ SupportedOn I y := by
  show SupportedOn I ((1 : RenamingGroup)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem renaming_fixes_partition_and_index_elements {γ : RenamingGroup} {I : Finset CoordSlot} (h : Renaming γ.1 I) :
    γ • partitionValue W (restrictTo I) = partitionValue W (restrictTo I) ∧ γ • indexElement W I = indexElement W I :=
  ⟨(SignedDigitExpansion.decomposition_eq ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (PartitionPath.F Y)) h.agreeOn_move.1),
    (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨γ, I⟩) (B' := SignedDigitExpansion.copySupport I) h.agreeOn_move.2).trans (one_smul _ _)⟩

theorem rho_smul_eqv_triple_form {x : DigitFamily W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {a : PrimePowerCoordSpace p j}
    (ha : Uniform2 (tripleForm _ ι a)) : rho2 _ ι g • x (tripleForm _ ι a) = x (tripleForm _ ι (g.1 a)) := by
  rw [hx _ _ ha, rho_apply_linear_form ι (two_le_of_prime p j)]

theorem nondegenerate_triple_form_survives (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : Uniform2 (tripleForm _ ι (basisImage g l)) :=
  (nondegenerate_family_iff.1 (nondegenerate_of_independent_mod_p ι (fun _ : Unit => basisImage g l)
    (linearIndependent_unique_iff.2 (reduce_coeffs_survives_ne_zero g l)))).1 ()

theorem coordinate_expansion_top (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) :
    (coordinateExpansion ι g l).top W = partitionValue W (tripleForm _ ι (basisImage g l)) := by
  have hc := singleton_copySupport_is_coord (two_le_of_prime p j) (ι l)
  rw [SignedDigitExpansion.decomposition_eq]; show rho2 _ ι g • partitionValue W (restrictTo {digitIndex (p ^ (j + 1)) (ι l)}) = _
  rw [(copy_support_top (W := W) _).symm.trans (SignedDigitExpansion.Is.top hc), smul_partitionElement _ (SignedDigitExpansion.Is.compare_of_coordinate_dependence hc),
    ← linear_form_single_one, rho_apply_linear_form ι (two_le_of_prime p j)]

private theorem partition_element_digit_image_eq_foldr_box {K : Type} [Field K] {W : EquivariantModel K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → partitionValue W (restrictTo (L.toFinset.image fun l => digitIndex q (ι l))) =
      (L.map fun l => partitionValue W (restrictTo {digitIndex q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← partitionElement_const (W := W) ()]
    exact partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({digitIndex q (ι a)} : Finset CoordSlot) (L.toFinset.image fun l => digitIndex q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (digitIndex_injective q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, partitionElement_disjoint_union hd,
      partition_element_digit_image_eq_foldr_box q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem partition_element_digit_indices_eq_box_sum (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    partitionValue W (restrictTo (digitIndices q ι s)) = coneSum s fun l => partitionValue W (restrictTo {digitIndex q (ι l)}) := by
  have := partition_element_digit_image_eq_foldr_box (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem rho_smul_partition_element_digit_indices (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) :
    rho2 _ ι g • partitionValue W (restrictTo (digitIndices (p ^ (j + 1)) ι s)) = coneSum s fun l => partitionValue W (tripleForm _ ι (basisImage g l)) := by
  rw [partition_element_digit_indices_eq_box_sum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun l _ => by rw [← coordinate_expansion_top, SignedDigitExpansion.decomposition_eq]; rfl

theorem partition_element_initial_coords_eq_box_sum (ι : ℕ ↪ ℕ) {g : LinearGroup p j} {d : ℕ} (hg : finitaryLinearGroup.Support2 g d) :
    partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) ι d)) =
      coneSum (Finset.range d) fun l => partitionValue W (tripleForm _ ι (basisImage g l)) := by
  rw [← (renaming_fixes_partition_and_index_elements (W := W) (rho_renaming_of_supportedOn ι (two_le_of_prime p j) hg)).1]
  exact rho_smul_partition_element_digit_indices ι g (Finset.range d)

theorem signed_coordinate_sum_indicator (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    weightedBoxSum W ι g β = coneSum s fun l => partitionValue W (tripleForm _ ι (basisImage g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [weightedBoxSum, e]
  refine finsetBoxSum_congr fun l hl => ?_
  rw [hβ, ite_eq_left hl, coordinate_expansion_top]
  simp [level2]
  rw [Real.toNNReal_of_nonpos (by norm_num), MetricCone.zero_smul2, box_zero]

variable [W.IsDense]

theorem polar_fixed_pair_partition_element {Γ : Type} [Fintype Γ] {E : SampleDomain → Γ} (hE : Uniform2 E) {x : W.M.F}
    (hx : InFixedPolar x ∧ Invariant2 E x) : PolarFixedPair E x (partitionValue W E) := by
  obtain ⟨_, -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  have htop : SignedDigitExpansion.top W B = partitionValue W E := SignedDigitExpansion.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (SignedDigitExpansion.outputNode B).1, ?_, hx.2, htop ▸ partitionElement_fixedByStabilizer (SignedDigitExpansion.Is.compare_of_coordinate_dependence hB)⟩
  simpa using (polar_box_smul_opposites (SignedDigitExpansion.of_equiv2 B) ⟨(SignedDigitExpansion.outputNode B).1, (SignedDigitExpansion.on_top B).1.finitely_supported⟩
    ⟨(SignedDigitExpansion.outputNode B).2, (SignedDigitExpansion.on_top B).2.finitely_supported⟩ hx.1 (SignedDigitExpansion.cancelsOnSteps_of_on (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : WeightedSupportData W} {η l : ℝ} (h : Orthogonal2 p η l) {G : DigitFamily W j} (hG : Good D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : SampleDomain → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem nondegenerate_comp_reduction (hL : Uniform2 L) : Uniform2 (reduce2 p j ∘ L) := by
  convert hL.comp (uniform_fibers_surjective_add_hom (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem polar_fixed_pair_point_to_model (hL : Uniform2 L) : PolarFixedPair L (point2 G c L) (point2 G c' L) := by
  have hf := point_to_model_polar_and_fixed h hG (c := True) hL
  have hg := point_to_model_polar_and_fixed h hG (c := False) hL
  have hb := (hG.prepend_digit_up_grams_and_polar h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : PolarFixedPair L (prependDigit G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold point2; split_ifs
  exacts [polarFixedPair_self hf.1 hf.2, hd, hd.symm, polarFixedPair_self hg.1 hg.2]

theorem gram_point_to_model_point_to_model (hL : Uniform2 L) :
    pairing2 (point2 G c L) (point2 G c' L) = j * logWindowWidth η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.prepend_digit_up_grams_and_polar h hL).1
  unfold point2; split_ifs <;> simp_all [inner_self, inner_comm (G.up _ _), (hG.gram_and_norm_sq_prepend_digit h hL).2,
    hG.norm_sq_eq_weighted_step_sum h (nondegenerate_comp_reduction hL)] <;> ring

theorem gram_point_to_model_partition_element (hL : Uniform2 L) :
    pairing2 (point2 G c L) (partitionValue W L) = j * logWindowWidth η + if c then Real.log p else 0 := by
  unfold point2; split_ifs
  · rw [inner_comm, (hG.gram_and_norm_sq_prepend_digit h hL).1, add_comm]
  · rw [inner_comm, (hG.up_properties_of_le h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem sum_range_add_ite_mem {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem point_to_model_box_sum_polar_and_fixed (g : LinearGroup p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (basisImage g i).support ⊆ t) :
    InFixedPolar (coneSum s fun i => point2 G (c i) (evenForm (basisImage g i))) ∧
      Invariant2 (restrictTo (digitIndices (p ^ (j + 1)) evenEmbedding t)) (coneSum s fun i => point2 G (c i) (evenForm (basisImage g i))) := by
  have hm := fun i => point_to_model_polar_and_fixed h hG (c := c i) (nondegenerate_even_linear_form_survives2 g i)
  refine ⟨(finsetBoxSum_polarFixed_of_indep (independent_survives g s)
    fun i _ => polarFixedPair_self (hm i).1 (hm i).2).1, ?_⟩
  exact (fixed_set_closed_subcone _).1.coneSum fun i hi =>
    (hm i).2.mono (pair_index_mutual_dependence (triple_form_depends_on_digit_indices evenEmbedding (ht i hi)))

end MixedLift

open MixedLift

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : Orthogonal2 p η l) {G : DigitFamily W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem growth_sum_eq_mixed_lift_sum_one_empty (G : DigitFamily W j) (d : ℕ) : initialLiftSum G d = mixedBasisLiftSum G 1 ∅ d :=
  finsetBoxSum_congr fun l _ => by simp

private theorem gram_mixed_lift_sums (g : LinearGroup p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    pairing2 (mixedBasisLiftSum G g s d) (mixedBasisLiftSum G g s' d) = d * (j * logWindowWidth η) + (s ∩ s').card * Real.log p := by
  rw [mixed_lift_sum_eq_box_sum_range, mixed_lift_sum_eq_box_sum_range, (finsetBoxSum_polarFixed_of_indep (independent_survives g _)
      fun i _ => polar_fixed_pair_point_to_model h hG (c := i ∈ s) (c' := i ∈ s') (nondegenerate_even_linear_form_survives2 g i)).2.1,
    ← sum_range_add_ite_mem (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gram_point_to_model_point_to_model h hG (nondegenerate_even_linear_form_survives2 g i)]
  simp [Finset.mem_inter]

theorem MixedLift.growth_sum_eq_mixed_lift_sum_empty {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) : initialLiftSum G d = mixedBasisLiftSum G g ∅ d := by
  rw [growth_sum_eq_mixed_lift_sum_one_empty, ← subspace_lift_sum_eq_mixed_basis_lift_sum h hG (is_adapted_basis_empty_bot (one_supported_in_range d)), subspace_lift_sum_eq_mixed_basis_lift_sum h hG (is_adapted_basis_empty_bot hg)]

theorem subspace_lift_sum_bot : levelContribution G ⊥ d = initialLiftSum G d :=
  (subspace_lift_sum_eq_mixed_basis_lift_sum h hG (is_adapted_basis_empty_bot (one_supported_in_range d))).trans (growth_sum_eq_mixed_lift_sum_one_empty G d).symm

theorem subspace_lift_sum_succ (hB : baseSubmodule ≤ initialCoordSubspace p d) :
    levelContribution G baseSubmodule (d + 1) = levelContribution G baseSubmodule d ⊞₂ G.up (j + 1) (evenForm (basisVector d)) := by
  obtain ⟨g, s, hA⟩ := exists_adapted_basis hB
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG (hA.mono (Nat.le_succ d)), subspace_lift_sum_eq_mixed_basis_lift_sum h hG hA, mixed_lift_sum_eq_box_sum_range, mixed_lift_sum_eq_box_sum_range, Finset.range_add_one,
    (has_common_flat_cone_point_to_model h hG g (insert d (Finset.range d)) (· ∈ s)).insert2 (by simp), box_comm]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [point_to_model_of_not G hd, show basisImage g d = basisVector d from hA.1.1 d le_rfl]

theorem subspace_lift_sum_polar_fixed_gram_nonneg (hB : baseSubmodule ≤ initialCoordSubspace p d) :
    InFixedPolar (levelContribution G baseSubmodule d) ∧ Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) (levelContribution G baseSubmodule d) ∧
      ∀ u, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (levelContribution G baseSubmodule d) u := by
  obtain ⟨g, s, hA⟩ := exists_adapted_basis hB
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG hA, mixed_lift_sum_eq_box_sum_range]
  obtain ⟨hN, hRangeSpec⟩ := point_to_model_box_sum_polar_and_fixed h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, hRangeSpec, fun u hu => ?_⟩
  rw [inner_comm]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (sum_inner_le_inner_finset_box_sum u _ _)
  rw [inner_comm]
  exact gram_nonneg_of_le_self (equivariant_polar_family_point_to_model h hG) (point_to_model_mono h hG id) (nondegenerate_even_linear_form_survives2 g i) hu

theorem smul_subspace_lift_sum (hB : baseSubmodule ≤ initialCoordSubspace p d) {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d)
    (hB' : ∀ a, reduceCoeffs a ∈ baseSubmodule ↔ reduceCoeffs (g.1 a) ∈ otherSubmodule) : rho2 _ evenEmbedding g • levelContribution G baseSubmodule d = levelContribution G otherSubmodule d := by
  obtain ⟨g₀, s, hA⟩ := exists_adapted_basis hB
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG hA, subspace_lift_sum_eq_mixed_basis_lift_sum h hG (hA.move hg hB'), mixed_lift_sum_eq_box_sum_range, mixed_lift_sum_eq_box_sum_range, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => rho_smul_eqv_triple_form (equivariant_polar_family_point_to_model h hG).eqv evenEmbedding g (nondegenerate_even_linear_form_survives2 g₀ i)

theorem gram_and_add_subspace_lift_sums (hB : baseSubmodule ≤ initialCoordSubspace p d) (hB' : otherSubmodule ≤ initialCoordSubspace p d) : pairing2 (levelContribution G baseSubmodule d) (levelContribution G otherSubmodule d) =
    d * (j * logWindowWidth η) + Module.finrank (ZMod p) (baseSubmodule ⊓ otherSubmodule : Submodule (ZMod p) (CoordSpace p)) * Real.log p ∧
    levelContribution G baseSubmodule d ⊞₂ levelContribution G otherSubmodule d = levelContribution G (baseSubmodule ⊔ otherSubmodule) d ⊞₂ levelContribution G (baseSubmodule ⊓ otherSubmodule) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := exists_common_adapted_basis_sup_inf hB hB'
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG h1, subspace_lift_sum_eq_mixed_basis_lift_sum h hG h2, subspace_lift_sum_eq_mixed_basis_lift_sum h hG h3, subspace_lift_sum_eq_mixed_basis_lift_sum h hG h4, h4.finrank_eq_card2]
  refine ⟨gram_mixed_lift_sums h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (finsetBoxSum_polarFixed_of_indep (independent_survives g (.range d))
    fun i _ => polar_fixed_pair_point_to_model h hG (c := i ∈ s) (c' := i ∈ s') (nondegenerate_even_linear_form_survives2 g i)).2.2
  simp only [mixed_lift_sum_eq_box_sum_range]
  rw [P, P]
  refine finsetBoxSum_congr fun i _ => ?_
  unfold point2
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, box_comm]

theorem MixedLift.gram_subspace_lift_sum_partition_eq (hB : baseSubmodule ≤ initialCoordSubspace p d) :
    pairing2 (levelContribution G baseSubmodule d) (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) = pairing2 (levelContribution G baseSubmodule d) (fullSubspaceLiftSum G d) := by
  obtain ⟨g, s, hA⟩ := exists_adapted_basis hB
  rw [show fullSubspaceLiftSum G d = levelContribution G (initialCoordSubspace p d) d from rfl, subspace_lift_sum_eq_mixed_basis_lift_sum h hG hA, subspace_lift_sum_eq_mixed_basis_lift_sum h hG (is_adapted_basis_range_first_coords hA.1),
    gram_mixed_lift_sums h hG g hA.2.1, partition_element_initial_coords_eq_box_sum evenEmbedding hA.1, mixed_lift_sum_eq_box_sum_range,
    (finsetBoxSum_polarFixed_of_indep (independent_survives g _) fun i _ =>
      polar_fixed_pair_partition_element (nondegenerate_even_linear_form_survives2 g i) (point_to_model_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← sum_range_add_ite_mem hA.2.1]
  exact Finset.sum_congr rfl fun i _ => gram_point_to_model_partition_element h hG (nondegenerate_even_linear_form_survives2 g i)

theorem gram_subspace_lift_sum_up_even_linear_form (hB : baseSubmodule ≤ initialCoordSubspace p d) {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0)
    (hSupportSub3 : a.support ⊆ Finset.range d) : pairing2 (levelContribution G baseSubmodule d) (G.up (j + 1) (evenForm a)) = j * logWindowWidth η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_with_vector hB ha hSupportSub3
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG hA, mixed_lift_sum_eq_box_sum_range, ← hga, ← point_to_model_of_not G (Finset.notMem_empty i),
    (finsetBoxSum_box_single_of_indep (independent_survives g _)
      (fun k _ => point_to_model_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 g k)) (Finset.mem_range.2 hi)
      (polar_fixed_pair_point_to_model h hG (nondegenerate_even_linear_form_survives2 g i))).1,
    gram_point_to_model_point_to_model h hG (nondegenerate_even_linear_form_survives2 g i)]
  simp

theorem MixedLift.gram_partition_up_even_linear_form {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) (hSupportSub3 : a.support ⊆ Finset.range d) :
    pairing2 (partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d))) (G.up (j + 1) (evenForm a)) = j * logWindowWidth η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_with_vector (baseSubmodule := ⊥) bot_le ha hSupportSub3
  have hD := fun k => polar_fixed_pair_partition_element (nondegenerate_even_linear_form_survives2 g k) (point_to_model_polar_and_fixed h hG (c := False) (nondegenerate_even_linear_form_survives2 g k))
  have hU := hG.up_properties_of_le h j.le_succ
  rw [partition_element_initial_coords_eq_box_sum evenEmbedding hA.1, ← hga,
    (finsetBoxSum_box_single_of_indep (independent_survives g _)
      (fun k _ => ⟨(hD k).polarPrime, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (polar_fixed_pair_partition_element (nondegenerate_even_linear_form_survives2 g i) ⟨hU.1.outputNode _ (nondegenerate_even_linear_form_survives2 g i), hU.1.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_even_linear_form_survives2 g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (nondegenerate_even_linear_form_survives2 g i)

theorem add_growth_sum_eq_span_lift_add_up {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) (hSupportSub3 : a.support ⊆ Finset.range d) :
    prependDigit G (evenForm a) ⊞₂ initialLiftSum G d = levelContribution G (Submodule.span (ZMod p) {reduceCoeffs a}) d ⊞₂ G.up (j + 1) (evenForm a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := exists_adapted_basis_with_vector (baseSubmodule := ⊥) bot_le ha hSupportSub3
  have hA1 := is_adapted_basis_singleton_span hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (finsetBoxSum_box_single_of_indep
    (x := fun k => point2 G (k ∈ s) (evenForm (basisImage g k))) (independent_survives g _)
    (fun k _ => point_to_model_polar_and_fixed h hG (nondegenerate_even_linear_form_survives2 g k)) (Finset.mem_range.2 hi)
    (polar_fixed_pair_point_to_model h hG (c := i ∈ s) (c' := c) (nondegenerate_even_linear_form_survives2 g i))).2
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG hA1, growth_sum_eq_mixed_lift_sum_empty h hG hA.1, mixed_lift_sum_eq_box_sum_range, mixed_lift_sum_eq_box_sum_range, box_comm (prependDigit G _), ← hga,
    ← point_to_model_of_true G (Finset.mem_singleton_self i), ← point_to_model_of_not G (Finset.notMem_empty i), P, P]
  refine finsetBoxSum_congr fun k _ => ?_
  unfold point2
  by_cases hk : k = i
  · subst hk; simp [box_comm]
  · simp [hk]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
