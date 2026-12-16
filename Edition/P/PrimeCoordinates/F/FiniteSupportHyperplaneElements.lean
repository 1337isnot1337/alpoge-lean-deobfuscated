/- Reading edition
For prime p and ResidueClosureModel W, defines hyperplaneElement2 from kernels of dual
functional φ on s via coordLinearForm and indexElement and proves finite support.
Under W.IsDense, proves InFixedPolar and independence of s when SupportedIn s φ.
-/

module

public import P.PrimeCoordinates.E.EquivariantProjectiveLineOperations
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

def initialHyperplaneForms (ι : ℕ ↪ ℕ) (i : ℕ) (φ : CoordDual p) : SampleDomain → ({d : CoordSpace p // supportBelow p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => coordLinearForm p ι d.1 ω

namespace VectorHyperplaneConstruction
theorem two_le_prime : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem cancel_disjoint_index_extension [W.IsDense] {Γ : Type} {Z : SampleDomain → Γ} {I J : Finset CoordSlot} (hDataZ : DependsOn Z (I : Set CoordSlot))
    (hd : Disjoint I J) : partitionValue W (pair2 Z (restrictTo J)) ⊞₂ indexElement W (I ∪ J) = partitionValue W Z ⊞₂ indexElement W I := by
  have hDependsOn : DependsOn (restrictTo J) (J : Set CoordSlot) := dependsOn_iff_kerOn.2 le_rfl
  have hUnionAux := partition_index_opposite (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, SupportedOn (I ∪ J) y → MetricCone.PairingSumZero (indexElement W (I ∪ J)) (partitionValue W (restrictTo (I ∪ J))) y := fun hy =>
    PairingSumZero.symm ((hUnionAux.compatible_iff_inner_add_eq_zero _).1 hy.cancelsOnSteps)
  rw [(partitionElement_pair_of_indep (indep_of_disjoint_supports hDataZ hDependsOn hd)).1, indexElement_eq_box_union hd]
  exact PairingSumZero.box_assoc2 ((box_comm _ _).trans hUnionAux)
    (par (((partitionElement_fixedByStabilizer ⟨I, hDataZ⟩).supported_on_of_depends_on hDataZ).mono Finset.subset_union_left))
    (par (((partitionElement_fixedByStabilizer ⟨J, hDependsOn⟩).supported_on_of_depends_on hDependsOn).mono Finset.subset_union_right))

theorem renaming_smul_index_element {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) : g • indexElement W I = indexElement W I :=
  (CoordBlock.neg_eq_of_agreeOff_eq (B := ⟨g, I⟩) (B' := CoordBlock.ofFinset I) hg.move_coordinate_relations.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def copySupport (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CoordSlot := s.image fun l => digitIndex p (ι l)
def forms2 (S : Set (CoordSpace p)) : SampleDomain → (S → ZMod p) := fun ω d => coordLinearForm p ι d.1 ω
def hyp (s : Finset ℕ) (φ : CoordDual p) : Set (CoordSpace p) := {d | d.support ⊆ s ∧ φ d = 0}
def SupportedIn (s : Finset ℕ) (φ : CoordDual p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def hyperplaneElement2 (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : CoordDual p) : W.M.F :=
  partitionValue W (forms2 ι (hyp s φ)) ⊞₂ indexElement W (copySupport p ι s)

theorem supported_range_iff {i : ℕ} {φ : CoordDual p} :
    SupportedIn (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [SupportedIn]

omit [Fact p.Prime] in
theorem copy_support_union (s t : Finset ℕ) : copySupport p ι (s ∪ t) = copySupport p ι s ∪ copySupport p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem disjoint_copy_support {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (copySupport p ι s) (copySupport p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem triple_form_eq_linearCombination (d : CoordSpace p) (ω : SampleDomain) :
    coordLinearForm p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coord2 p (ι l) ω) d := rfl
theorem coord_eq_iff {l : ℕ} {ω ω' : SampleDomain} : coord2 p l ω = coord2 p l ω' ↔ ω (digitIndex p l) = ω' (digitIndex p l) := by
  have h : Setoid.ker (coord2 p l) = agreeOn {digitIndex p l} := singleton_copySupport_is_coord two_le_prime l
  simpa [PartitionPathRenaming.agree_on_iff] using Setoid.ext_iff.1 h ω ω'
theorem copy_restriction_eq_iff {s : Finset ℕ} {ω ω' : SampleDomain} :
    restrictTo (copySupport p ι s) ω = restrictTo (copySupport p ι s) ω' ↔ ∀ l ∈ s, coord2 p (ι l) ω = coord2 p (ι l) ω' := by
  simp only [coord_eq_iff]
  exact PartitionPathRenaming.agree_on_iff.trans Finset.forall_mem_image

variable {ι}
theorem triple_form_eq_of_agree {d : CoordSpace p} {ω ω' : SampleDomain} (h : ∀ l ∈ d.support, coord2 p (ι l) ω = coord2 p (ι l) ω') :
    coordLinearForm p ι d ω = coordLinearForm p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem triple_form_depends_on {d : CoordSpace p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (coordLinearForm p ι d) (copySupport p ι s : Set CoordSlot) := fun _ _ e => triple_form_eq_of_agree fun _ hl =>
  coord_eq_iff.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem triple_form_loc (d : CoordSpace p) : Loc (coordLinearForm p ι d) := ⟨_, triple_form_depends_on subset_rfl⟩
theorem hyperplane_forms_depends_on (s : Finset ℕ) (φ : CoordDual p) : DependsOn (forms2 ι (hyp s φ)) (copySupport p ι s : Set CoordSlot) :=
  fun _ _ e => funext fun d => triple_form_depends_on d.2.1 e
theorem triple_form_eq_of_mem_span {S : Set (CoordSpace p)} {ω ω' : SampleDomain} (h : ∀ d ∈ S, coordLinearForm p ι d ω = coordLinearForm p ι d ω') {d : CoordSpace p}
    (hd : d ∈ Submodule.span (ZMod p) S) : coordLinearForm p ι d ω = coordLinearForm p ι d ω' := by
  simp only [triple_form_eq_linearCombination] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem partition_forms_eq_of_single_span {S : Set (CoordSpace p)} {d : CoordSpace p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    partitionValue W (forms2 ι S) = partitionValue W (coordLinearForm p ι d) :=
  partitionElement_eq_of_refines (fun _ _ e => funext fun d' => triple_form_eq_of_mem_span (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem dual_eq_zero_of_support {φ : CoordDual p} {d : CoordSpace p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem partition_hyp_union_eq_pair {s t : Finset ℕ} {φ : CoordDual p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    partitionValue W (forms2 ι (hyp (s ∪ t) φ)) = partitionValue W (pair2 (forms2 ι (hyp s φ)) (restrictTo (copySupport p ι t))) := by
  refine partitionElement_eq_of_refines (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have hFilterOutSupp : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have hFilterInHyp : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, dual_eq_zero_of_support fun l hl => h l (hFilterOutSupp l hl), add_zero] at ker
    change coordLinearForm p ι d ω = coordLinearForm p ι d ω'
    rw [← sum, linear_form_add]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, hFilterInHyp⟩)
      (triple_form_eq_of_agree fun l hl => (copy_restriction_eq_iff ι).1 (congrArg Prod.snd e) l (hFilterOutSupp l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (copy_restriction_eq_iff ι).2 fun l hl => ?_
    rw [← linear_form_single_one]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem smul_hyperplane_element (g : RenamingGroup) (s : Finset ℕ) (φ : CoordDual p) :
    g • hyperplaneElement2 W ι s φ = partitionValue W (rename2 g (forms2 ι (hyp s φ))) ⊞₂ g • indexElement W (copySupport p ι s) := by
  rw [hyperplaneElement2, smul_box2, smul_partitionElement g ⟨_, hyperplane_forms_depends_on s φ⟩]
theorem supported_partition_triple_form {d : CoordSpace p} {s : Finset ℕ} (h : d.support ⊆ s) : SupportedOn (copySupport p ι s) (partitionValue W (coordLinearForm p ι d)) :=
  (partitionElement_fixedByStabilizer (triple_form_loc d)).supported_on_of_depends_on (triple_form_depends_on h)
theorem supported_partition_hyp_forms (s : Finset ℕ) (φ : CoordDual p) : SupportedOn (copySupport p ι s) (partitionValue W (forms2 ι (hyp s φ))) :=
  (partitionElement_fixedByStabilizer ⟨_, hyperplane_forms_depends_on s φ⟩).supported_on_of_depends_on (hyperplane_forms_depends_on s φ)
theorem supported_index_element (I : Finset CoordSlot) : SupportedOn I (indexElement W I) := supported_of_adapted_path (PartitionPath.supported_negative_step le_top)
theorem polar_index_element (I : Finset CoordSlot) : InFixedPolar (indexElement W I) := polar_of_adapted_path ⟨I, PartitionPath.supported_negative_step le_top⟩
theorem supported_hyperplane_element (s : Finset ℕ) (φ : CoordDual p) : SupportedOn (copySupport p ι s) (hyperplaneElement2 W ι s φ) :=
  (supported_on_closed_subcone _).1.box _ (supported_partition_hyp_forms s φ) _ (supported_index_element _)

variable [W.IsDense]
theorem polar_hyperplane_element (s : Finset ℕ) (φ : CoordDual p) : InFixedPolar (hyperplaneElement2 W ι s φ) := by
  have top : DependsOn (restrictTo (copySupport p ι s)) (copySupport p ι s : Set CoordSlot) := dependsOn_iff_kerOn.2 le_rfl
  simpa [hyperplaneElement2] using (polar_box_smul_opposites (partition_index_opposite (copySupport p ι s)) ⟨polar_partitionElement ⟨_, top⟩, (partitionElement_fixedByStabilizer ⟨_, top⟩).finitely_supported ⟨_, top⟩⟩
    ⟨polar_index_element _, _, supported_index_element _⟩ (polar_partitionElement ⟨_, hyperplane_forms_depends_on s φ⟩) (supported_partition_hyp_forms s φ).cancelsOnSteps 1).2
theorem hyperplane_element_eq_of_support {s t : Finset ℕ} {φ : CoordDual p} (hs : SupportedIn s φ) (ht : SupportedIn t φ) :
    hyperplaneElement2 W ι s φ = hyperplaneElement2 W ι t φ := by
  have hUnionInvariant : ∀ {s : Finset ℕ} (t : Finset ℕ), SupportedIn s φ → hyperplaneElement2 W ι (s ∪ t) φ = hyperplaneElement2 W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, hyperplaneElement2, partition_hyp_union_eq_pair fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      copy_support_union, cancel_disjoint_index_extension (hyperplane_forms_depends_on s φ) (disjoint_copy_support ι Finset.disjoint_sdiff), hyperplaneElement2]
  rw [← hUnionInvariant t hs, ← hUnionInvariant s ht, Finset.union_comm]
end VectorHyperplaneConstruction

end AuxiliaryTheory.PrimeCoordinates
