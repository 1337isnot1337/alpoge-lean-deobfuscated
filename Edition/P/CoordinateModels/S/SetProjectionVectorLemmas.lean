/- Reading edition
Proves vector-level facts about set projections from a projector family, including
composition as intersection, membership criteria for graded subspaces, block-wise
preservation, and partitions of unity by fibers.
-/

module

public import P.CoordinateModels.G.GradedProjectionsAndIntervalActions

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} (G : ProjectorGrading M ι)

theorem set_proj_apply_set_proj (s s' : Set ι) (v : M.toSubmoduleModel.W) : (G.setProj s).1 ((G.setProj s').1 v) = (G.setProj (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.setProj_mul_setProj s s')) v

theorem mem_sub_iff {s : Set ι} {v : M.toSubmoduleModel.W} : (fun _ : Unit => v) ∈ (G.sub2 s).1 ↔ (G.setProj s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.setProj s).1 (u ()) = v := congrFun e ()
  rw [← e, set_proj_apply_set_proj, Set.inter_self]

theorem set_proj_mem_graded (s : Set ι) (v : M.toSubmoduleModel.W) : (fun _ : Unit => (G.setProj s).1 v) ∈ (G.sub2 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem set_proj_empty : G.setProj ∅ = 0 := by simp [ProjectorGrading.setProj]

theorem mem_graded_of_proj_vanish {s : Set ι} {v : M.toSubmoduleModel.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.sub2 s).1 := by
  have split : G.setProj s + G.setProj sᶜ = 1 := by rw [← G.setProj_union_of_disjoint disjoint_compl_right,
      Set.union_compl_self, G.setProj_univ]
  have off : (G.setProj sᶜ).1 v = 0 := by
    rw [ProjectorGrading.setProj, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.setProj s).1 v + (G.setProj sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← mem_sub_iff] at sum

theorem apply_mem_graded_of_blocks {s s' : Set ι} {f : M.toSubmoduleModel.endomorphismAlgebra} (hf : ∀ i ∈ s,
    ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toSubmoduleModel.W} (hWitness : (fun _ : Unit => v) ∈ (G.sub2 s).1) : (fun _ : Unit => f.1 v) ∈ (G.sub2 s').1 := by
  refine G.endoMap_sub_le_sup (f := f) (fun i hi => ?_) ⟨_, hWitness, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine mem_graded_of_proj_vanish G (v := f.1 ((G.setProj {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.setProj_singleton]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sum_fiber_set_proj_eq_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.setProj {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [ProjectorGrading.setProj, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem set_proj_eq_zero_of_disjoint {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.setProj s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.EmbeddedRealization
