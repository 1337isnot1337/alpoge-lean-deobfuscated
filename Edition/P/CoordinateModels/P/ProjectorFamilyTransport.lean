/- Reading edition
Proves identities for set projections built from an orthogonal projector family and shows
endomorphisms intertwining projectors along a map send graded subspaces accordingly,
defining transporter and sandwich-kernel submodules.
-/

module

public import P.CoordinateModels.G.GradedProjectionsAndIntervalActions
public import P.Auxiliary.E.EndomorphismImagesAndDimensionBounds

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.CommutingPolynomialEvaluation
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} (G : ProjectorGrading M ι)

theorem set_proj_empty : G.setProj ∅ = 0 := by simp [ProjectorGrading.setProj]

theorem set_proj_mul_proj_of_mem {s : Set ι} {i : ι} (h : i ∈ s) : G.setProj s * G.π i = G.π i := by
  rw [← G.setProj_singleton, G.setProj_mul_setProj, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem set_proj_mul_proj_of_not_mem {s : Set ι} {i : ι} (h : i ∉ s) : G.setProj s * G.π i = 0 := by
  rw [← G.setProj_singleton, G.setProj_mul_setProj, Set.inter_singleton_eq_empty.2 h, set_proj_empty G]

theorem mul_set_proj_eq_of_proj {f g : M.toSubmoduleModel.endomorphismAlgebra} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.setProj s = g * G.setProj s := by
  simp only [ProjectorGrading.setProj, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem eq_zero_of_mul_proj_eq_zero {f : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.setProj_univ, mul_set_proj_eq_of_proj G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem mul_proj_eq_proj_mul_proj (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem set_proj_mul_set_proj_of_maps_to (hs : ∀ i ∈ s, φ i ∈ s') : G.setProj s' * f * G.setProj s = f * G.setProj s :=
  mul_set_proj_eq_of_proj G fun i hi => by rw [mul_assoc, h, ← mul_assoc, set_proj_mul_proj_of_mem G (hs i hi)]

theorem set_proj_mul_eq_zero_of_maps_out (hs : ∀ i ∈ s, φ i ∉ s') : G.setProj s' * f * G.setProj s = 0 := by
  rw [mul_set_proj_eq_of_proj G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, set_proj_mul_proj_of_not_mem G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem map_sub_le_of_maps_to (hs : ∀ i ∈ s, φ i ∈ s') : (G.sub2 s).mapEnd f ≤ G.sub2 s' :=
  (G.map_sub_le_image_of_proj_shift (mul_proj_eq_proj_mul_proj G h) s).trans (G.sub_mono_on_support fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def transporterSpace (A B : M.Sub Unit) : Submodule K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | A.mapEnd f ≤ B}
  add_mem' {f g} hf hg := (Sub.mapEnd_add_le f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.mapEnd_zero A).trans_le bot_le
  smul_mem' c f hf := (Sub.endoMap_smul_le c f A).trans hf

def sandwichKernel (e' e : M.toSubmoduleModel.endomorphismAlgebra) : Submodule K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem mem_sandwich_kernel_iff {e' e f : M.toSubmoduleModel.endomorphismAlgebra} : f ∈ sandwichKernel e' e ↔ e' * f * e = 0 := .rfl

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.CommutingPolynomialEvaluation
