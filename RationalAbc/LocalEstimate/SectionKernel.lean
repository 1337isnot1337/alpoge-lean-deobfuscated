import RationalAbc.LocalEstimate.ValuedSubspaces

/-!
# Evaluating a reduced kernel

Project 11, P.M66684:17–76, P.M40518:54–63 and P.M35098:70–79.
A section is a vector u with t(u) in the constraint space Λ.
Regard it as (u,t(u)) in the kernel of [t | −1] on the direct
sum of the full first factor and Λ. Projection recovers u injectively.

Compare two such presentations over possibly different fields. With
equal domain lengths, the increase in kernel length equals the loss
of image length. Evaluation can only decrease the resulting relative
value. For reduction we still require the inclusions and length
identifications relating the two presentations.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
namespace SectionCosts
open LinearSystems LinearSystems.SubmoduleModel.Sub LinearSystems.ValuedSpace Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {K : Type} [Field K] {M : ValuedSpace.{0} K} (t : Matrix κ ι K) (Λ : M.Sub κ)

def graphMatrix {R : Type} [CommRing R] (a : Matrix κ ι R) : Matrix κ (ι ⊕ κ) R :=
  fromCols a (-1)

abbrev graphKernel : M.Sub (ι ⊕ κ) :=
  (⊤ : M.Sub ι).blockSum Λ ⊓ comap2 (graphMatrix t) ⊥

omit [DecidableEq ι] in
theorem mem_graphKernel {x : ι ⊕ κ → M.W} : x ∈ (graphKernel t Λ).1 ↔
    (fun k => x (.inr k)) ∈ Λ.1 ∧ matrixAction M.W t (fun i => x (.inl i)) = fun k => x (.inr k) := by
  simp only [mem_inf2, mem_prod, mem_top2, true_and, mem_comap2, mem_bot2, graphMatrix,
    matrixAction_fromCols, matrixAction_neg_apply, matrixAction_one_apply, add_neg_eq_zero]

theorem project_graphKernel :
    (graphKernel t Λ).map (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) = Λ.comap2 t := by
  refine ext2 fun y => ?_
  simp only [mem_map2, mem_graphKernel, mem_comap2, matrixAction_fromCols,
    matrixAction_one_apply, matrixAction_zero_apply, add_zero]
  constructor
  · rintro ⟨x, ⟨hx, e⟩, rfl⟩
    exact e ▸ hx
  · exact fun hy => ⟨Sum.elim y (matrixAction M.W t y), ⟨hy, rfl⟩, rfl⟩

theorem kernel_project :
    graphKernel t Λ ⊓ comap2 (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)) ⊥ = ⊥ := by
  refine le_bot_iff.1 fun x hx => mem_bot2.2 ?_
  obtain ⟨hx, h₀⟩ := mem_inf2.1 hx
  rw [mem_comap2, mem_bot2, matrixAction_fromCols, matrixAction_one_apply,
    matrixAction_zero_apply, add_zero] at h₀
  have h₁ := ((mem_graphKernel t Λ).1 hx).2
  rw [h₀, map_zero] at h₁
  funext j
  cases j with
  | inl i => exact congrFun h₀ i
  | inr k => exact (congrFun h₁ k).symm

theorem length_graphKernel :
    subspaceLength (graphKernel t Λ) = subspaceLength (M := M) (Λ.comap2 t) := by
  rw [length_eq_map_add_kernel (fromCols (1 : Matrix ι ι K) (0 : Matrix ι κ K)),
    project_graphKernel, kernel_project, dim_bot, add_zero]

/-- Rank-nullity with the constraint preimage as the kernel. -/
theorem length_graphDomain :
    Fintype.card ι * M.totalValue + subspaceLength Λ =
      subspaceLength (M := M) (((⊤ : M.Sub ι).blockSum Λ).map (graphMatrix t)) +
        subspaceLength (M := M) (Λ.comap2 t) := by
  have law := length_eq_map_add_kernel (M := M) (graphMatrix t) ((⊤ : M.Sub ι).blockSum Λ)
  rw [length_blockSum, length_top] at law
  rw [← length_graphKernel]
  exact law

omit [DecidableEq ι] [DecidableEq κ] in
/-- P.M35098:70–79. A is the reduced space of sections. B is the space
of sections of the reduced constraints. The space V contains the
evaluation of A. -/
theorem relative_evaluation (ev : Matrix Unit ι K) {A B : M.Sub ι} {V : M.Sub Unit}
    (sub : A ≤ B) (low : A.map ev ≤ V) :
    ValuedLattice.rel (B.map ev) V ≤ subspaceLength B - subspaceLength A := by
  refine (ValuedLattice.rel_anti_right _ low).trans ?_
  rw [← rel_toReal]
  refine (ENNReal.toReal_mono (rel_ne_top B A)
    (MeasuredSystem2.rel_map_le M.toMeasuredSystem ev B A)).trans_eq ?_
  rw [rel_toReal, ValuedLattice.rel, inf_eq_right.2 sub, val_eq_dim, val_eq_dim]

/-- The cut error is the directed relative value of the new evaluation
against V. A lies in the new section space and has the old length. -/
theorem cut_of_graph {K' : Type} [Field K'] {M' : ValuedSpace.{0} K'}
    (t' : Matrix κ ι K') (Λ' : M'.Sub κ) (ev : Matrix Unit ι K') {A : M'.Sub ι}
    {V : M'.Sub Unit} {δ : ℝ} (mass : M.totalValue = M'.totalValue)
    (value : subspaceLength Λ = subspaceLength Λ')
    (same : subspaceLength A = subspaceLength (M := M) (Λ.comap2 t))
    (sub : A ≤ Λ'.comap2 t') (low : A.map ev ≤ V)
    (loss : subspaceLength (M := M) (((⊤ : M.Sub ι).blockSum Λ).map (graphMatrix t)) -
      subspaceLength (M := M') (((⊤ : M'.Sub ι).blockSum Λ').map (graphMatrix t')) ≤ δ) :
    ValuedLattice.rel ((Λ'.comap2 t').map ev) V ≤ δ := by
  refine (relative_evaluation ev sub low).trans ?_
  have below := length_graphDomain t Λ
  have above := length_graphDomain t' Λ'
  rw [mass, value] at below
  rw [same]
  linarith only [below, above, loss]

end SectionCosts
end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
