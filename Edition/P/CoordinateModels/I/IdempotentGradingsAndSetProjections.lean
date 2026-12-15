/- Reading edition
Defines complete orthogonal idempotent families on a dimension theory, their set
projections and image subspaces, proving lattice and additivity laws, plus span
constructions and an interval stabilizer subalgebra.
-/

module

public import P.Analytic.L.LibraryRootAggregator
import P.CoordinateModels.M.MatrixFramesAndTensorSpans
import P.CoordinateModels.I.IntervalQuotientEndomorphismDescent

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure respectsWeights (M : FiniteRankModel.{0} K) (ι : Type) where
  π : ι →₀ M.toSubmoduleModel.endomorphismAlgebra
  idem : ∀ i, π i * π i = π i
  trace_zero_on_real_span : ∀ i i', i ≠ i' → π i * π i' = 0
  total : π.sum (fun _ f => f) = 1

namespace respectsWeights
variable {ι : Type} (G : respectsWeights M ι)
open Classical in
def prob (s : Set ι) : M.toSubmoduleModel.endomorphismAlgebra := G.π.sum fun i f => if i ∈ s then f else 0
def sub2 (s : Set ι) : M.Sub Unit := Sub.mapEnd (G.prob s) ⊤
def weightedCoeffBound (S : M.Sub Unit) : Prop := ∀ i, S.mapEnd (G.π i) ≤ S

open Classical in
private theorem projection_eq_sum (s : Set ι) : G.prob s = ∑ i ∈ G.π.support, if i ∈ s then G.π i else 0 := rfl
open Classical in
private theorem projection_mul_pi (s : Set ι) (i : ι) : G.prob s * G.π i = if i ∈ s then G.π i else 0 := by
  rw [projection_eq_sum, Finset.sum_mul]
  by_cases hi : i ∈ G.π.support
  · rw [Finset.sum_eq_single i (fun j _ hj => by simp [G.trace_zero_on_real_span j i hj]) (absurd hi)]
    simp [G.idem]
  · simp [Finsupp.notMem_support_iff.1 hi]
theorem setProj_singleton (i : ι) : G.prob {i} = G.π i := by
  classical
  simp [respectsWeights.prob, Finsupp.sum, eq_comm]
theorem setProj_mul_setProj (s s' : Set ι) : G.prob s * G.prob s' = G.prob (s ∩ s') := by
  classical
  rw [projection_eq_sum G s', Finset.mul_sum, projection_eq_sum G (s ∩ s')]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_ite, mul_zero, projection_mul_pi]
  split_ifs <;> simp_all
theorem setProj_univ : G.prob Set.univ = 1 := by
  simpa [prob] using G.total
theorem setProj_union_of_disjoint {s s' : Set ι} (h : Disjoint s s') : G.prob (s ∪ s') = G.prob s + G.prob s' := by
  classical
  simp only [projection_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hs : i ∈ s <;> simp [hs, Set.disjoint_left.1 h]
private theorem setProj_apply_setProj (s s' : Set ι) (w : M.toSubmoduleModel.W) :
    (G.prob s).1 ((G.prob s').1 w) = (G.prob (s ∩ s')).1 w := by
  rw [← G.setProj_mul_setProj]; rfl
private theorem mem_iff_projection_eq_self {s : Set ι} {x : Unit → M.toSubmoduleModel.W} :
    x ∈ (G.sub2 s).1 ↔ (G.prob s).1 (x ()) = x () := by
  refine ⟨?_, fun h => ⟨x, trivial, funext fun _ => h⟩⟩
  rintro ⟨y, -, rfl⟩
  exact (G.setProj_apply_setProj s s _).trans (by rw [Set.inter_self]; rfl)
private theorem map_setProj_le_of_proj_le {s : Set ι} {A S : M.Sub Unit} (h : ∀ i ∈ s, A.mapEnd (G.π i) ≤ S) :
    A.mapEnd (G.prob s) ≤ S := by
  classical
  rw [projection_eq_sum]
  refine Finset.sum_induction _ (fun f => A.mapEnd f ≤ S)
    (fun f g hf hg => (Sub.mapEnd_add_le f g A).trans (sup_le hf hg))
    (by simp [Sub.mapEnd_zero]) fun i _ => ?_
  split_ifs <;> simp_all [Sub.mapEnd_zero]
private theorem sub_singleton_eq_map_top (i : ι) : G.sub2 {i} = Sub.mapEnd (G.π i) ⊤ := by
  rw [sub2, G.setProj_singleton]
private theorem map_setProj_mul_le_sub (s : Set ι) (f : M.toSubmoduleModel.endomorphismAlgebra) (A : M.Sub Unit) :
    A.mapEnd (G.prob s * f) ≤ G.sub2 s := by
  exact (Sub.mapEnd_mul _ _ _).trans_le ((Sub.gc_mapEnd_comapEnd _).monotone_l le_top)
theorem sub_mono_on_support {s s' : Set ι} (h : ∀ i ∈ s, G.π i ≠ 0 → i ∈ s') : G.sub2 s ≤ G.sub2 s' := by
  refine G.map_setProj_le_of_proj_le fun i hi => ?_
  by_cases h0 : G.π i = 0
  · simp [h0, Sub.mapEnd_zero]
  · simpa [G.projection_mul_pi, h i hi h0] using G.map_setProj_mul_le_sub s' (G.π i) ⊤
theorem sub_univ : G.sub2 Set.univ = ⊤ := by
  rw [sub2, setProj_univ, Sub.mapEnd_one]
theorem sub_empty : G.sub2 ∅ = ⊥ := by
  simp [sub2, prob, Finsupp.sum, Sub.mapEnd_zero]
theorem sub_inter (s s' : Set ι) : G.sub2 (s ∩ s') = G.sub2 s ⊓ G.sub2 s' := by
  refine le_antisymm (le_inf (G.sub_mono_on_support fun i hi _ => hi.1) (G.sub_mono_on_support fun i hi _ => hi.2))
    fun x ⟨h₁, h₂⟩ => G.mem_iff_projection_eq_self.2 ?_
  rw [← G.setProj_apply_setProj, G.mem_iff_projection_eq_self.1 h₂, G.mem_iff_projection_eq_self.1 h₁]
theorem scheme_sub_le_sum_pair {s : Set ι} {S : M.Sub Unit} (h : ∀ i ∈ s, G.sub2 {i} ≤ S) : G.sub2 s ≤ S := by
  exact G.map_setProj_le_of_proj_le fun i hi => (G.sub_singleton_eq_map_top i).symm.trans_le (h i hi)
theorem endoMap_sub_le_sup {s : Set ι} {S : M.Sub Unit} {f : M.toSubmoduleModel.endomorphismAlgebra}
    (h : ∀ i ∈ s, (G.sub2 {i}).mapEnd f ≤ S) :
    (G.sub2 s).mapEnd f ≤ S := by
  exact (Sub.gc_mapEnd_comapEnd f).l_le (G.scheme_sub_le_sum_pair fun i hi => (Sub.gc_mapEnd_comapEnd f).le_u (h i hi))
theorem map_sub_le_image_of_proj_shift {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι}
    (h : ∀ i, f * G.π i = G.π (φ i) * f * G.π i)
    (s : Set ι) : (G.sub2 s).mapEnd f ≤ G.sub2 (φ '' s) := by
  refine G.endoMap_sub_le_sup fun i hi => ?_
  rw [G.sub_singleton_eq_map_top, ← Sub.mapEnd_mul, h, ← G.setProj_singleton (φ i), mul_assoc]
  exact (G.map_setProj_mul_le_sub _ _ _).trans (G.sub_mono_on_support fun j hj _ => ⟨i, hi, hj.symm⟩)
theorem kernel_graded_of_intertwining {f : M.toSubmoduleModel.endomorphismAlgebra} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) :
    G.weightedCoeffBound (Sub.comapEnd f ⊥) := by
  refine fun i => (Sub.gc_mapEnd_comapEnd f).le_u ?_
  rw [← Sub.mapEnd_mul, h, Sub.mapEnd_mul, le_bot_iff.1 ((Sub.gc_mapEnd_comapEnd f).l_u_le ⊥)]
  exact (Sub.gc_mapEnd_comapEnd _).l_bot.le
private theorem weightedCoeffBound.inf_sub_disjoint_union {G : respectsWeights M ι} {S : M.Sub Unit} (h : G.weightedCoeffBound S) {s s' : Set ι}
    (hs : Disjoint s s') : S ⊓ G.sub2 (s ∪ s') = S ⊓ G.sub2 s ⊔ S ⊓ G.sub2 s' := by
  refine le_antisymm (fun x ⟨hS, hu⟩ => ?_)
    (sup_le (inf_le_inf_left _ (G.sub_mono_on_support fun i hi _ => .inl hi))
    (inf_le_inf_left _ (G.sub_mono_on_support fun i hi _ => .inr hi)))
  have part t : (fun _ => (G.prob t).1 (x ())) ∈ (S ⊓ G.sub2 t).1 :=
    ⟨G.map_setProj_le_of_proj_le (fun i _ => h i) ⟨x, hS, rfl⟩, (Sub.gc_mapEnd_comapEnd _).monotone_l le_top ⟨x, hS, rfl⟩⟩
  convert Submodule.add_mem_sup (part s) (part s') using 1
  exact funext fun _ => (G.mem_iff_projection_eq_self.1 hu).symm.trans (congrArg (fun f => f.1 (x ())) (G.setProj_union_of_disjoint hs))
private theorem weightedCoeffBound.dim_inf_sub_disjoint_union {G : respectsWeights M ι} {S : M.Sub Unit} (h : G.weightedCoeffBound S) {s s' : Set ι}
    (hs : Disjoint s s') : size2 (S ⊓ G.sub2 (s ∪ s')) = size2 (S ⊓ G.sub2 s) + size2 (S ⊓ G.sub2 s') := by
  have e : G.sub2 s ⊓ G.sub2 s' = ⊥ := by rw [← G.sub_inter, hs.inter_eq, G.sub_empty]
  rw [h.inf_sub_disjoint_union hs, ← dim_sup_add_dim_inf,
    le_bot_iff.1 ((inf_le_inf inf_le_right inf_le_right).trans e.le), dim_bot, add_zero]
theorem weightedCoeffBound.dim_inf_sub_finset_iUnion {G : respectsWeights M ι} {S : M.Sub Unit} (h : G.weightedCoeffBound S) {κ : Type} (t : Finset κ)
    (s : κ → Set ι) (hs : (t : Set κ).PairwiseDisjoint s) :
    size2 (S ⊓ G.sub2 (⋃ k ∈ t, s k)) = ∑ k ∈ t, size2 (S ⊓ G.sub2 (s k)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [G.sub_empty, dim_bot]
  | insert k t hk ih =>
    rw [Finset.sum_insert hk, Finset.set_biUnion_insert, h.dim_inf_sub_disjoint_union, ih (hs.subset (by simp))]
    exact Set.disjoint_iUnion₂_right.2 fun j hj => hs (by simp) (by simp [hj])
      fun e => hk (e ▸ hj)
end respectsWeights

section FiniteIndices
variable {ι : Type} [Fintype ι]
theorem exists_tensor_span (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K
      {x | ∃ v ∈ b, ∃ w : M.toSubmoduleModel.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} := by
  obtain ⟨t, s, h⟩ := RankData.exists_section_pair b
  exact ⟨_, h.map_pow_eq_tensor_span U⟩
def tensorSpan2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (exists_tensor_span b U).choose
private theorem vectorTimesRow_val (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    (tensorSpan2 b U).1 = RankData.tensorSpan b U := by
  exact (exists_tensor_span b U).choose_spec
theorem vectorTimesRow_le_iff {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    tensorSpan2 b U ≤ S ↔ ∀ v ∈ b, U.mapVector v ≤ S := by
  show (tensorSpan2 b U).1 ≤ S.1 ↔ _
  rw [vectorTimesRow_val, Submodule.span_le]
  constructor
  · intro hS v hWitness x hx
    obtain ⟨w, hw, rfl⟩ := Sub.mem_vectorImage.1 hx
    exact hS ⟨v, hWitness, w, hw, rfl⟩
  · rintro hS _ ⟨v, hWitness, w, hw, rfl⟩
    exact hS v hWitness (Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩)
theorem vectorTimesRow_sup (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    tensorSpan2 (b ⊔ b') U = tensorSpan2 b U ⊔ tensorSpan2 b' U := by
  refine le_antisymm (vectorTimesRow_le_iff.2 fun v hWitness x hx => ?_)
    (sup_le (vectorTimesRow_le_iff.2 fun v hWitness => vectorTimesRow_le_iff.1 le_rfl v (Submodule.mem_sup_left hWitness))
      (vectorTimesRow_le_iff.2 fun v hWitness => vectorTimesRow_le_iff.1 le_rfl v (Submodule.mem_sup_right hWitness)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hWitness
  obtain ⟨w, hw, rfl⟩ := Sub.mem_vectorImage.1 hx
  simp only [Pi.add_apply, add_smul]
  exact Submodule.add_mem_sup (vectorTimesRow_le_iff.1 le_rfl c hc (Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩))
    (vectorTimesRow_le_iff.1 le_rfl c' hc' (Sub.mem_vectorImage.2 ⟨w, hw, rfl⟩))
theorem vectorTimesRow_inf (b b' : Submodule K (ι → K)) (U : M.Sub Unit) :
    tensorSpan2 (b ⊓ b') U = tensorSpan2 b U ⊓ tensorSpan2 b' U := by
  ext x
  simp [vectorTimesRow_val, RankData.mem_tensor_span_iff, forall_and] <;> tauto
theorem dim_tensor_span (b : Submodule K (ι → K)) (U : M.Sub Unit) :
    size2 (tensorSpan2 b U) = Module.finrank K b * size2 U := by
  obtain ⟨t, s, h⟩ := RankData.exists_section_pair b
  exact (congrArg size2 (Subtype.ext ((vectorTimesRow_val b U).trans (h.map_pow_eq_tensor_span U).symm))).trans
    (h.dim_map_pow_eq U)
end FiniteIndices

section SubmoduleSequence
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
theorem exists_induced_quotient_matrix_map (hBA : B ≤ A) (t : Matrix κ κ M.toSubmoduleModel.endomorphismAlgebra) (hA : A.mapEndMatrix t ≤ A)
    (hB : B.mapEndMatrix t ≤ B) :
    ∃ g : (M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B hBA (rel_ne_top _ _)).toSubmoduleModel.endomorphismAlgebra, ∀ x : A.1,
      g.1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk ⟨endMatrixAction t x.1, hA ⟨x.1, x.2, rfl⟩⟩ := by
  exact RankData.exists_induced_quotient_matrix_map hBA t hA hB
def intervalStabilizer (b a : M.Sub Unit) : Subalgebra K M.toSubmoduleModel.endomorphismAlgebra where
  carrier := {f | a.mapEnd f ≤ a ∧ b.mapEnd f ≤ b}
  mul_mem' {f g} hf hg :=
    ⟨(Sub.mapEnd_mul f g a).trans_le (((Sub.gc_mapEnd_comapEnd f).monotone_l hg.1).trans hf.1),
    (Sub.mapEnd_mul f g b).trans_le (((Sub.gc_mapEnd_comapEnd f).monotone_l hg.2).trans hf.2)⟩
  add_mem' {f g} hf hg := ⟨(Sub.mapEnd_add_le f g a).trans (sup_le hf.1 hg.1),
    (Sub.mapEnd_add_le f g b).trans (sup_le hf.2 hg.2)⟩
  algebraMap_mem' r := by
    constructor <;> rintro _ ⟨x, hx, rfl⟩ <;> exact Submodule.smul_mem _ r hx
theorem exists_interval_action_hom {b a : M.Sub Unit} (h : b ≤ a) :
    ∃ ψ : intervalStabilizer b a →ₐ[K] (M.interval b a h).toSubmoduleModel.endomorphismAlgebra,
      (∀ f (S : M.Sub Unit), S ≤ a →
        (intervalMap h Unit S).mapEnd (ψ f) = intervalMap h Unit (S.mapEnd f.1)) ∧
    ∀ f, ψ f = 0 ↔ a.mapEnd f.1 ≤ b := by
  have ha (f : intervalStabilizer b a) : a.mapEnd f.1 ≤ a := f.2.1
  choose g hg using fun f : intervalStabilizer b a => RankData.exists_descends h f.1 f.2.1 f.2.2
  have e := RankData.descends_algebra_map h (R := K)
  refine ⟨{
      toFun := g
      map_one' := (hg 1).unique2 (by simpa using e 1) (ha 1)
      map_mul' := fun f f' => (hg _).unique2 ((hg f).mul (hg f') f'.2.1) (ha _)
      map_zero' := (hg 0).unique2 (by simpa using e 0) (ha 0)
      map_add' := fun f f' => (hg _).unique2 ((hg f).add (hg f') f.2.1 f'.2.1) (ha _)
      commutes' := fun r => (hg _).unique2 (e r) (ha _) },
    fun f S hS => (hg f).interval_map_map_of_descends f.2.1 hS, fun f => (hg f).descends_eq_zero_iff f.2.1⟩
end SubmoduleSequence

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
