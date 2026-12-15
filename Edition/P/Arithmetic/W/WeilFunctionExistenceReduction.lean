/- Reading edition
Reduces existence of Weil functions to the existence of a finite atlas plus a criterion
for atlases, choosing at each point and place a chart that maximizes the box norm of
coordinates.
-/

module
public import P.Arithmetic.W.WeilFunctionReductionStatements
import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.Complete2
open NumberField

namespace finiteWeilFromAtlas
variable {k : Type} [Field k] [NumberField k] {V : Variety2 k} {q s : ℕ}

private def maxCoordNorm (𝒜 : V.Atlas2 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.RationalPoint2 F) (w : IndexSet F) (i : Fin (q + 1)) : ℝ :=
  (insert 1 (Finset.univ.image fun j => w.norm (P.value2 (𝒜.t i j)))).max'
    (Finset.insert_nonempty _ _)

private theorem norm_coord_le_boxMax (𝒜 : V.Atlas2 q s) {F : Type} [Field F] [NumberField F]
    [Algebra k F] (P : V.RationalPoint2 F) (w : IndexSet F) (i : Fin (q + 1)) (j : Fin s) :
    w.norm (P.value2 (𝒜.t i j)) ≤ maxCoordNorm 𝒜 P w i := by
  unfold maxCoordNorm
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ j, rfl⟩)

private theorem maxCoordNorm_le_of_forall_le (𝒜 : V.Atlas2 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.RationalPoint2 F) (w : IndexSet F) (i : Fin (q + 1)) {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ j, w.norm (P.value2 (𝒜.t i j)) ≤ B) : maxCoordNorm 𝒜 P w i ≤ B := by
  unfold maxCoordNorm
  refine Finset.max'_le _ _ _ fun y hy => ?_
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact hB
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact h j

private theorem exists_maximizing_chart (𝒜 : V.Atlas2 q s) {F : Type} [Field F] [NumberField F] [Algebra k F]
    (P : V.RationalPoint2 F) (w : IndexSet F) : ∃ i, 𝒜.IsMaximizingPair P w i := by
  classical
  obtain ⟨i₀, hi₀⟩ := 𝒜.covers P.pt
  obtain ⟨i, hi, hMinIdx⟩ := (Finset.univ.filter fun i => P.pt ∈ (𝒜.U i).1).exists_min_image
    (maxCoordNorm 𝒜 P w) ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi₀⟩⟩
  refine ⟨i, (Finset.mem_filter.1 hi).2, fun i' hi' B hB h j => ?_⟩
  exact (norm_coord_le_boxMax 𝒜 P w i j).trans
    ((hMinIdx i' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩)).trans (maxCoordNorm_le_of_forall_le 𝒜 P w i' hB h))

end finiteWeilFromAtlas

open finiteWeilFromAtlas in
theorem weil_function_exists_reduction : finiteWeilFromAtlas := by
  intro hExistsCover hAux k _ _ V D
  obtain ⟨q, s, 𝒜, -, hf⟩ := hExistsCover k V Unit fun _ => D
  choose f hf using hf ()
  refine ⟨fun F _ _ _ P w => -Real.log (w.norm (P.value2 (f (exists_maximizing_chart 𝒜 P w).choose))),
    ?_⟩
  exact hAux k V q s 𝒜 D f _ hf fun F _ _ _ P w =>
    ⟨_, (exists_maximizing_chart 𝒜 P w).choose_spec, rfl⟩

end ArithmeticCore.Complete2
