/- Reading edition
Proves basic properties of set projections acting on vectors, showing composition gives
intersections, membership in images means being fixed, support-respecting maps preserve
graded pieces, and partition sums equal the identity.
-/

module

public import P.CoordinateModels.I.IdempotentGradingsAndSetProjections

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} (G : respectsWeights M ι)

theorem set_proj_apply_set_proj (s s' : Set ι) (v : M.toSubmoduleModel.W) : (G.prob s).1 ((G.prob s').1 v) = (G.prob (s ∩ s')).1 v := by
  rw [← G.setProj_mul_setProj]; rfl

theorem mem_sub_iff {s : Set ι} {v : M.toSubmoduleModel.W} :
    (fun _ : Unit => v) ∈ (G.sub2 s).1 ↔ (G.prob s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.prob s).1 (x ()) = v := congrFun hx ()
  rw [set_proj_apply_set_proj, Set.inter_self]

theorem set_proj_mem_graded (s : Set ι) (v : M.toSubmoduleModel.W) : (fun _ : Unit => (G.prob s).1 v) ∈ (G.sub2 s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem set_proj_empty : G.prob ∅ = 0 := by
  simp [respectsWeights.prob]

theorem mem_graded_of_proj_vanish {s : Set ι} {v : M.toSubmoduleModel.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.sub2 s).1 := by
  have h0 : (G.prob sᶜ).1 v = 0 := by
    simp only [respectsWeights.prob, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (mem_sub_iff G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.setProj_union_of_disjoint disjoint_compl_right, Set.union_compl_self, G.setProj_univ] :
      G.prob s + G.prob sᶜ = 1)) v

theorem apply_mem_graded_of_blocks {s s' : Set ι} {f : M.toSubmoduleModel.endomorphismAlgebra}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.toSubmoduleModel.W}
    (hWitness : (fun _ : Unit => v) ∈ (G.sub2 s).1) : (fun _ : Unit => f.1 v) ∈ (G.sub2 s').1 := by
  refine G.endoMap_sub_le_sup (fun i hi => ?_) ⟨fun _ => v, hWitness, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.setProj_singleton]; exact (mem_sub_iff G (v := x ())).1 hx
  refine mem_graded_of_proj_vanish G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem sum_fiber_set_proj_eq_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.prob {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [respectsWeights.prob, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem set_proj_eq_zero_of_disjoint {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.prob s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ExistsMeasure
