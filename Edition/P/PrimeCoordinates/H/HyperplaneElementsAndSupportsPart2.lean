/- Reading edition
Defines hyperplane elements from linear forms restricted to finite coordinate sets,
combined with index elements. Proves locality, support and invariance properties, and
independence from the chosen supporting set.
-/

module

public import P.PrimeCoordinates.P.ProjectiveInterpolationClosedConesPart2

import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

set_option linter.dupNamespace false

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def initialHyperplaneForms (ι : ℕ ↪ ℕ) (i : ℕ) (φ : CoordDual p) : SampleDomain → ({d : CoordSpace p // supportBelow p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => tripleForm p ι d.1 ω

namespace Admissibility

private theorem supportedOn_partition_of_dependsOn {Γ : Type} {Z : SampleDomain → Γ} {I : Finset CoordSlot}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) : SupportedOn I (partitionValue W Z) :=
  Invariant2.supported_on_of_depends_on (partitionElement_fixedByStabilizer ⟨I, hDataZ⟩) hDataZ

theorem twice_last_radius_le_twice_total : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem cancel_disjoint_index_extension [W.IsDense] {Γ : Type} {Z : SampleDomain → Γ} {I J : Finset CoordSlot}
    (hDataZ : DependsOn Z (I : Set CoordSlot)) (hd : Disjoint I J) :
    partitionValue W (pair2 Z (restrictTo J)) ⊞₂ indexElement W (I ∪ J) = partitionValue W Z ⊞₂ indexElement W I := by
  have hDependsOnJ := (dependsOn_iff_kerOn.2 le_rfl : DependsOn (restrictTo J) (J : Set CoordSlot))
  rw [(partitionElement_pair_of_indep (indep_of_disjoint_supports hDataZ hDependsOnJ hd)).1, indexElement_eq_box_union hd]
  exact Filtration2.IsOpposite.box_add_assoc (partition_index_opposite (W := W) (I ∪ J)).symm
    (supportedOn_partition_of_dependsOn (hDataZ.mono (Finset.coe_subset.2 Finset.subset_union_left))).eval_pairing_cancels.symm
    (supportedOn_partition_of_dependsOn (hDependsOnJ.mono (Finset.coe_subset.2 Finset.subset_union_right))).eval_pairing_cancels.symm

theorem renaming_smul_index_element {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) : g • indexElement W I = indexElement W I :=
  (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨g, I⟩) (B' := SignedDigitExpansion.copySupport I) hg.agreeOn_move.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)

def copySupport (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CoordSlot := s.image fun l => digitIndex p (ι l)

def forms2 (S : Set (CoordSpace p)) : SampleDomain → (S → ZMod p) := fun ω d => tripleForm p ι d.1 ω

def hyp (s : Finset ℕ) (φ : CoordDual p) : Set (CoordSpace p) := {d | d.support ⊆ s ∧ φ d = 0}

def SupportedIn (s : Finset ℕ) (φ : CoordDual p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0

def hyperplaneElement2 (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : CoordDual p) : W.M.F :=
  partitionValue W (forms2 ι (hyp s φ)) ⊞₂ indexElement W (copySupport p ι s)

theorem supported_range_iff {i : ℕ} {φ : CoordDual p} :
    SupportedIn (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by
  simp only [SupportedIn, Finset.mem_range, not_lt]

omit [Fact p.Prime] in
theorem copy_support_union (s t : Finset ℕ) : copySupport p ι (s ∪ t) = copySupport p ι s ∪ copySupport p ι t :=
  Finset.image_union s t

omit [Fact p.Prime] in
theorem disjoint_copy_support {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (copySupport p ι s) (copySupport p ι t) :=
  (Finset.disjoint_image fun _ _ hab => ι.injective (congrArg Prod.snd hab)).2 h

theorem sum_term_eq_triple_form (d : CoordSpace p) (ω : SampleDomain) :
    tripleForm p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coord2 p (ι l) ω) d := rfl

theorem coord_eq_iff {l : ℕ} {ω ω' : SampleDomain} :
    coord2 p l ω = coord2 p l ω' ↔ ω (digitIndex p l) = ω' (digitIndex p l) := by
  have hs : SizedIndex.size (digitIndex p l) = p := show p - 2 + 2 = p from Nat.sub_add_cancel twice_last_radius_le_twice_total
  unfold coord2
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω (digitIndex p l)).isLt hs),
    Nat.mod_eq_of_lt (lt_of_lt_of_eq (ω' (digitIndex p l)).isLt hs), Fin.val_inj]

theorem copy_restriction_eq_iff {s : Finset ℕ} {ω ω' : SampleDomain} :
    restrictTo (copySupport p ι s) ω = restrictTo (copySupport p ι s) ω' ↔ ∀ l ∈ s, coord2 p (ι l) ω = coord2 p (ι l) ω' := by
  refine ⟨fun h l hl => coord_eq_iff.2 (congrFun h ⟨_, Finset.mem_image_of_mem _ hl⟩), fun h => ?_⟩
  funext ⟨n, hn⟩
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
  exact coord_eq_iff.1 (h l hl)

variable {ι}

theorem triple_form_eq_of_agree {d : CoordSpace p} {ω ω' : SampleDomain}
    (h : ∀ l ∈ d.support, coord2 p (ι l) ω = coord2 p (ι l) ω') : tripleForm p ι d ω = tripleForm p ι d ω' :=
  Finsupp.sum_congr fun l hl => by rw [h l hl]

theorem triple_form_depends_on {d : CoordSpace p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (tripleForm p ι d) (copySupport p ι s : Set CoordSlot) := fun _ _ h' => triple_form_eq_of_agree fun _ hl =>
  coord_eq_iff.2 (h' _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl))))

theorem triple_form_loc (d : CoordSpace p) : Loc (tripleForm p ι d) := ⟨_, triple_form_depends_on (subset_refl _)⟩

theorem hyperplane_forms_depends_on (s : Finset ℕ) (φ : CoordDual p) :
    DependsOn (forms2 ι (hyp s φ)) (copySupport p ι s : Set CoordSlot) :=
  fun _ _ h => funext fun d => triple_form_depends_on d.2.1 h

theorem triple_form_eq_of_mem_span {S : Set (CoordSpace p)} {ω ω' : SampleDomain} (h : ∀ d ∈ S, tripleForm p ι d ω = tripleForm p ι d ω')
    {d : CoordSpace p} (hd : d ∈ Submodule.span (ZMod p) S) : tripleForm p ι d ω = tripleForm p ι d ω' := by
  rw [sum_term_eq_triple_form, sum_term_eq_triple_form]
  exact LinearMap.eqOn_span' (fun x hx => by rw [← sum_term_eq_triple_form, ← sum_term_eq_triple_form]; exact h x hx) hd

theorem partition_forms_eq_of_single_span {S : Set (CoordSpace p)} {d : CoordSpace p} (hd : d ∈ S)
    (h : S ⊆ Submodule.span (ZMod p) {d}) : partitionValue W (forms2 ι S) = partitionValue W (tripleForm p ι d) :=
  partitionElement_eq_of_refines (fun _ _ hω => funext fun x => triple_form_eq_of_mem_span (S := {d}) (by simpa using hω) (h x.2))
    fun _ _ hω => congrFun hω ⟨d, hd⟩

theorem dual_eq_zero_of_support {φ : CoordDual p} {d : CoordSpace p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) :
    φ d = 0 := by
  rw [← Finsupp.sum_single d, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  show φ (Finsupp.single l (d l)) = 0
  rw [← Finsupp.smul_single_one, map_smul, h l hl, _root_.smul_zero]

theorem partition_hyp_union_eq_pair {s t : Finset ℕ} {φ : CoordDual p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    partitionValue W (forms2 ι (hyp (s ∪ t) φ)) = partitionValue W (pair2 (forms2 ι (hyp s φ)) (restrictTo (copySupport p ι t))) := by
  apply partitionElement_eq_of_refines
  · intro ω ω' hω
    simp only [pair2, Prod.mk.injEq] at hω
    funext ⟨d, hSubsetUnion, hDegree14⟩
    have hsplit := Finsupp.filter_add_filter_not d (· ∈ s)
    have hd₂ : (d.filter fun l => ¬ l ∈ s).support ⊆ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (hSubsetUnion hl.1)).resolve_left hl.2
    have hd₁ : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => by rw [Finsupp.support_filter, Finset.mem_filter] at hl; exact hl.2, ?_⟩
      have := congrArg φ hsplit
      rwa [map_add, dual_eq_zero_of_support fun l hl => h l (hd₂ hl), add_zero, hDegree14] at this
    show tripleForm p ι d ω = tripleForm p ι d ω'
    rw [← hsplit, congrFun (linear_form_add ι _ _) ω, congrFun (linear_form_add ι _ _) ω']
    exact congr_arg₂ (· + ·) (congrFun hω.1 ⟨_, hd₁⟩)
      (triple_form_eq_of_agree fun l hl => (copy_restriction_eq_iff ι).1 hω.2 l (hd₂ hl))
  · intro ω ω' hω
    simp only [pair2, Prod.mk.injEq]
    refine ⟨funext fun ⟨d, hds, hDegree14⟩ => congrFun hω ⟨d, hds.trans Finset.subset_union_left, hDegree14⟩,
      (copy_restriction_eq_iff ι).2 fun l hl => ?_⟩
    have := congrFun hω ⟨_, Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩
    simpa only [forms2, linear_form_single_one] using this

theorem smul_hyperplane_element (g : RenamingGroup) (s : Finset ℕ) (φ : CoordDual p) :
    g • hyperplaneElement2 W ι s φ = partitionValue W (rename2 g (forms2 ι (hyp s φ))) ⊞₂ g • indexElement W (copySupport p ι s) := by
  rw [hyperplaneElement2, smul_box2, smul_partitionElement g ⟨_, hyperplane_forms_depends_on s φ⟩]

theorem supported_partition_triple_form {d : CoordSpace p} {s : Finset ℕ} (h : d.support ⊆ s) :
    SupportedOn (copySupport p ι s) (partitionValue W (tripleForm p ι d)) := supportedOn_partition_of_dependsOn (triple_form_depends_on h)

theorem supported_partition_hyp_forms (s : Finset ℕ) (φ : CoordDual p) :
    SupportedOn (copySupport p ι s) (partitionValue W (forms2 ι (hyp s φ))) := supportedOn_partition_of_dependsOn (hyperplane_forms_depends_on s φ)

theorem supported_index_element (I : Finset CoordSlot) : SupportedOn I (indexElement W I) :=
  supported_of_adapted_path (PartitionPath.supported_negative_step le_top)

theorem index_element_in_fixed_polar (I : Finset CoordSlot) : InFixedPolar (indexElement W I) := polar_of_adapted_path ⟨I, PartitionPath.supported_negative_step le_top⟩

theorem supported_hyperplane_element (s : Finset ℕ) (φ : CoordDual p) : SupportedOn (copySupport p ι s) (hyperplaneElement2 W ι s φ) := by
  intro g I' hg hdis
  rw [hyperplaneElement2, smul_box2, supported_partition_hyp_forms s φ g I' hg hdis, supported_index_element _ g I' hg hdis]

variable [W.IsDense]

theorem polar_hyperplane_element (s : Finset ℕ) (φ : CoordDual p) : InFixedPolar (hyperplaneElement2 W ι s φ) := by
  set I := copySupport p ι s
  have hI := (dependsOn_iff_kerOn.2 le_rfl : DependsOn (restrictTo I) (I : Set CoordSlot))
  simpa [hyperplaneElement2] using (polar_box_smul_opposites (partition_index_opposite (W := W) I) ⟨polar_partitionElement ⟨I, hI⟩, I, supportedOn_partition_of_dependsOn hI⟩
    ⟨index_element_in_fixed_polar I, I, supported_index_element I⟩ (polar_partitionElement ⟨_, hyperplane_forms_depends_on s φ⟩)
    (supported_partition_hyp_forms s φ).eval_pairing_cancels 1).2

theorem hyperplane_element_eq_of_support {s t : Finset ℕ} {φ : CoordDual p} (hs : SupportedIn s φ) (ht : SupportedIn t φ) :
    hyperplaneElement2 W ι s φ = hyperplaneElement2 W ι t φ := by
  have key : ∀ {s t : Finset ℕ}, SupportedIn s φ → hyperplaneElement2 W ι (s ∪ t) φ = hyperplaneElement2 W ι s φ := fun hs => by
    rw [← Finset.union_sdiff_self_eq_union, hyperplaneElement2, hyperplaneElement2,
      partition_hyp_union_eq_pair fun l hl => hs l (Finset.mem_sdiff.1 hl).2, copy_support_union,
      cancel_disjoint_index_extension (hyperplane_forms_depends_on _ φ) (disjoint_copy_support ι Finset.disjoint_sdiff)]
  rw [← key (t := t) hs, Finset.union_comm, key ht]

end Admissibility

end AuxiliaryTheory.PrimeCoordinates
