/- Reading edition
Splits subobjects along a pair of integral filtrations into graded pieces given by
projector images, showing the split preserves rank, top and bottom, maps, comaps and block
sums, and fixes cell-split subobjects.
-/

module
public import P.Auxiliary.O.OppositeSplittingProjectors

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.JointFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def gradedPiece (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ productSub fun _ => z.step m) ⊔ productSub fun _ => z.step (m + 1)) ⊓ productSub fun _ => z'.step (-m)
def inducedMap (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, gradedPiece z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.toSubmoduleModel.endomorphismAlgebra}

theorem split_monotone : Monotone (inducedMap z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem gradedPiece_le_split (m : ℤ) (S : M.Sub ι) : gradedPiece z z' m S ≤ inducedMap z z' S := le_iSup (gradedPiece z z' · S) m

theorem constPow_unit_eq (U : M.Sub Unit) : (productSub fun _ : Unit => U) = U :=
  SubmoduleModel.Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem mul_apply_of_eq {f g k : M.toSubmoduleModel.endomorphismAlgebra} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem diffProj_apply (m : ℤ) (w : M.W) : (leadingCoefficientSpace e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace SplitData
variable (c : SplitData z z' R e)
include c

theorem mem_step_iff_fixed {m : ℤ} {x : ι → M.W} : x ∈ (productSub fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [mem_sigmaTensor_iff, ← c.commutant_bound_of_pow_sub m, mem_endoMap_top_iff_fixed (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem mem_step_succ_iff_fixed {m : ℤ} {x : ι → M.W} :
    x ∈ (productSub fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.mem_step_iff_fixed (m := m + 1)

theorem mem_dual_step_iff_kernel {m : ℤ} {x : ι → M.W} : x ∈ (productSub fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [mem_sigmaTensor_iff, ← c.range_one_sub_projector_succ m, mem_endoMap_top_iff_fixed (c.one_sub_projector_idempotent (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem sigma_tensor_step_eq_map_end_top (m : ℤ) : (productSub fun _ : ι => z.step m) = (⊤ : M.Sub ι).mapEnd (e m) :=
  SubmoduleModel.Sub.ext fun _ => c.mem_step_iff_fixed.trans (mem_endoMap_top_iff_fixed (c.idem m)).symm

omit [Fintype ι] in
theorem sum_diffProj_eq_self (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (leadingCoefficientSpace e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.sum_gradedProjector_eq_one]
  rfl

theorem mem_gradedPiece_iff {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (gradedPiece z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (leadingCoefficientSpace e m).1 (s i)) = x := by
  have idem := mul_apply_of_eq (c.idem (m + 1))
  simp only [gradedPiece, mem_inf2, mem_sup2, c.mem_step_iff_fixed, c.mem_step_succ_iff_fixed, c.mem_dual_step_iff_kernel]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [diffProj_apply, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [diffProj_apply, fix, sub_eq_add_neg]⟩, fun i => by simp [diffProj_apply, fix, idem]⟩

theorem gradedPiece_eq_image (m : ℤ) (S : M.Sub ι) : gradedPiece z z' m S = (S ⊓ productSub fun _ => z.step m).mapEnd (leadingCoefficientSpace e m) :=
  SubmoduleModel.Sub.ext fun _ => c.mem_gradedPiece_iff.trans (by simp only [Sub.mem_mapEnd, mem_inf2, c.mem_step_iff_fixed, and_assoc])

theorem mem_split_iff {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (inducedMap z z' S).1 ↔ ∀ m, (fun i => (leadingCoefficientSpace e m).1 (x i)) ∈ (gradedPiece z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : inducedMap z z' S ≤ (gradedPiece z z' m S).comapEnd (leadingCoefficientSpace e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.mem_gradedPiece_iff.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.mem_gradedPiece_iff.2 ⟨s, hs, fix, funext fun i => (mul_apply_of_eq (c.gradedProjector_idempotent l) _).symm⟩
    · simp only [Sub.mem_comapEnd, mul_apply_of_eq (c.gradedProjector_mul_eq_zero hl.symm)]
      exact zero_mem _
  · rw [← c.sum_diffProj_eq_self x]
    exact (inducedMap z z' S).1.sum_mem fun m _ => gradedPiece_le_split m S (h m)

theorem gradedPiece_split_eq (m : ℤ) (S : M.Sub ι) : gradedPiece z z' m (inducedMap z z' S) = gradedPiece z z' m S := by
  refine SubmoduleModel.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.mem_gradedPiece_iff.1 hx
  · exact c.mem_split_iff.1 hs m
  · exact c.mem_gradedPiece_iff.2 ⟨_, gradedPiece_le_split m S hx, fun i => mul_apply_of_eq (c.projector_mul_graded_of_le le_rfl) _,
      funext fun i => mul_apply_of_eq (c.gradedProjector_idempotent m) _⟩

theorem rank_inf_step_eq_add (m : ℤ) (S : M.Sub ι) : FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => z.step m) =
    FiniteRankModel.size2 (gradedPiece z z' m S) + FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ productSub fun _ => z.step m) ⊓ Sub.comapEnd (leadingCoefficientSpace e m) ⊥ = S ⊓ productSub fun _ => z.step (m + 1 : ℤ) := by
    refine SubmoduleModel.Sub.ext fun x => ?_
    simp only [mem_inf2, Sub.mem_comapEnd, mem_bot2, c.mem_step_iff_fixed, funext_iff, Pi.zero_apply, diffProj_apply, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, mul_apply_of_eq (c.projector_mul_of_le (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.gradedPiece_eq_image, ← ker]
  exact FiniteRankModel.dim_eq_endo_add_ker _ _

theorem rank_split_inf_step_eq (m : ℤ) (S : M.Sub ι) :
    FiniteRankModel.size2 (M := M) (inducedMap z z' S ⊓ productSub fun _ => z.step m) = FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → FiniteRankModel.size2 (M := M) (T ⊓ productSub fun _ => z.step n) = 0 :=
    fun T n h => by rw [step_eq_bot_of_radius_lt c.int h, sigmaTensor_bot, inf_bot_eq, FiniteRankModel.dim_bot]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.rank_inf_step_eq_add _ (inducedMap z z' S), c.rank_inf_step_eq_add _ S, c.gradedPiece_split_eq, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.rank_inf_step_eq_add _ (inducedMap z z' S), c.rank_inf_step_eq_add _ S, c.gradedPiece_split_eq, sub_add_cancel, ih]

theorem rank_split_eq (S : M.Sub ι) : FiniteRankModel.size2 (inducedMap z z' S) = FiniteRankModel.size2 S := by
  have := c.rank_split_inf_step_eq (-R) S
  rwa [step_eq_top_of_le_neg_radius c.int le_rfl, sigmaTensor_top, inf_top_eq, inf_top_eq] at this

theorem graph_subgroup_top_eq : inducedMap z z' (⊤ : M.Sub ι) = ⊤ := FiniteRankModel.eq_of_le_of_dim_le le_top (c.rank_split_eq ⊤).ge

theorem split_bot : inducedMap z z' (⊥ : M.Sub ι) = ⊥ := (FiniteRankModel.eq_of_le_of_dim_le bot_le (c.rank_split_eq ⊥).le).symm

theorem map_split_le (t : Matrix κ ι K) (A : M.Sub ι) : (inducedMap z z' A).map t ≤ inducedMap z z' (A.map t) := by
  rw [inducedMap, inducedMap, FiniteRankModel.map_iSup2]
  refine iSup_mono fun m => ?_
  rw [c.gradedPiece_eq_image, c.gradedPiece_eq_image, ← Sub.mapEnd_map]
  refine Sub.map_end_mono _ ((map_inf_le2 _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.sigma_tensor_step_eq_map_end_top, c.sigma_tensor_step_eq_map_end_top, ← Sub.mapEnd_map]
  exact Sub.map_end_mono _ le_top

theorem split_comap_le (t : Matrix κ ι K) (B : M.Sub κ) : inducedMap z z' (B.comap2 t) ≤ (inducedMap z z' B).comap2 t :=
  map_le_iff_le_comap2.1 ((c.map_split_le t _).trans (split_monotone (map_le_iff_le_comap2.2 le_rfl)))

theorem gradedPiece_sum (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    gradedPiece z z' m (A.blockSum B) = (gradedPiece z z' m A).blockSum (gradedPiece z z' m B) := by
  refine SubmoduleModel.Sub.ext fun x => ?_
  simp only [c.mem_gradedPiece_iff, Sub.mem_prod2]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, hAEq⟩, b, hb, fb, hBEq⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun hAEq i, congrFun hBEq k]

theorem split_sum (A : M.Sub ι) (B : M.Sub κ) : inducedMap z z' (A.blockSum B) = (inducedMap z z' A).blockSum (inducedMap z z' B) :=
  SubmoduleModel.Sub.ext fun _ => by simp only [c.mem_split_iff, c.gradedPiece_sum, Sub.mem_prod2, forall_and]

theorem split_compatible (S : M.Sub Unit) : Filtration2.IsCellSplit z z' (inducedMap z z' S) :=
  (c.isCellSplit_iff _).2 fun m => Sub.endoMap_le_iff.2 fun _ hx => gradedPiece_le_split m S (c.mem_split_iff.1 hx m)

theorem split_eq_self_of_compatible {S : M.Sub Unit} (h : Filtration2.IsCellSplit z z' S) : inducedMap z z' S = S := by
  refine FiniteRankModel.eq_of_le_of_dim_le (iSup_le fun m => ?_) (c.rank_split_eq S).ge
  rw [c.gradedPiece_eq_image]
  exact (Sub.map_end_mono _ inf_le_left).trans ((c.isCellSplit_iff S).1 h m)

theorem rank_split_inf_real_step (S : M.Sub Unit) (b : ℝ) :
    FiniteRankModel.size2 (M := M) (inducedMap z z' S ⊓ z.step b) = FiniteRankModel.size2 (M := M) (S ⊓ z.step b) := by
  have := c.rank_split_inf_step_eq ⌈b⌉ S
  rwa [constPow_unit_eq, ← c.int.1 b] at this
end SplitData

end LocalModels.JointFiltration
end AuxiliaryTheory
