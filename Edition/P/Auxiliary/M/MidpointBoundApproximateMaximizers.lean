/- Reading edition
Shows functions satisfying a quadratic midpoint bound admit sharp approximate maximizers
whose projections are close, then combines these estimates under a finite renaming group
to find a maximizer near a fixed point.
-/

module

public import P.Auxiliary.R.RenamingFixedPointProjectionsPart2

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory
open CompleteCATZeroSpace
namespace MidpointSplitting

structure MidpointBound {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ) :
    Prop where
  bdd : BddAbove (Ψ '' 𝓕)
  mid : ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, ∃ u ∈ 𝓕, (Ψ y + Ψ z) / 2 + Λ * dist (π y) (π z) ^ 2 / 8 - ε ≤ Ψ u

structure SharpApproxMaximizer {F X : Type} [MetricSpace X] (𝓕 : Set F) (π : F → X) (Λ ε : ℝ) (Ψ : F → ℝ)
    (y : F) : Prop where
  mem : y ∈ 𝓕
  le : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + ε
  sharp_inequalities_and_all_degrees : ∀ z ∈ 𝓕, Ψ z ≤ Ψ y + 4 * ε - Λ * dist (π y) (π z) ^ 2 / 4

section Metric
variable {F X : Type} [MetricSpace X] {𝓕 : Set F} {π : F → X} {Λ ε a : ℝ} {Ψ otherWeight3 : F → ℝ} {y y' : F}

theorem MidpointBound.exists_sharpApproxMaximizer (h : MidpointBound 𝓕 π Λ ε Ψ) (ne : 𝓕.Nonempty) (hε : 0 < ε) :
    ∃ y, SharpApproxMaximizer 𝓕 π Λ ε Ψ y := by
  have top : ∀ z ∈ 𝓕, Ψ z ≤ sSup (Ψ '' 𝓕) := fun z hz => le_csSup h.bdd ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨y, hy, rfl⟩, hSupSubEpsLtPsi⟩ :=
    exists_lt_of_lt_csSup (ne.image Ψ) (sub_lt_self (sSup (Ψ '' 𝓕)) hε)
  refine ⟨y, hy, fun z hz => by linarith [top z hz], fun z hz => ?_⟩
  obtain ⟨u, hu, hmid⟩ := h.mid y hy z hz
  linarith [top u hu]

theorem SharpApproxMaximizer.dist_le_of_equal_value (h : SharpApproxMaximizer 𝓕 π Λ ε Ψ y) (hΛ : 0 < Λ) {z : F} (hz : z ∈ 𝓕)
    (e : Ψ z = Ψ y) : dist (π y) (π z) ≤ 4 * √(ε / Λ) := by
  have sq : (dist (π y) (π z) / 4) ^ 2 ≤ ε / Λ := by
    rw [le_div_iff₀ hΛ]
    nlinarith [h.sharp_inequalities_and_all_degrees z hz]
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt sq)]

theorem SharpApproxMaximizer.dist_le2 (h : SharpApproxMaximizer 𝓕 π Λ ε Ψ y) (h' : SharpApproxMaximizer 𝓕 π Λ ε otherWeight3 y') (hΛ : 0 < Λ)
    (hε : 0 ≤ ε) (ha : 0 ≤ a) (distBound2 : (Ψ y - otherWeight3 y) - (Ψ y' - otherWeight3 y') ≤ a * dist (π y) (π y')) :
    dist (π y) (π y') ≤ 2 * a / Λ + 4 * √(ε / Λ) := by
  have s1 := h.sharp_inequalities_and_all_degrees y' h'.mem
  have s2 := h'.sharp_inequalities_and_all_degrees y h.mem
  rw [dist_comm (π y')] at s2
  have hr := Real.sq_sqrt (div_nonneg hε hΛ.le)
  have hSqrtEpsDivNonneg := Real.sqrt_nonneg (ε / Λ)
  generalize dist (π y) (π y') = d at *
  generalize √(ε / Λ) = r at *
  have key : Λ * d ^ 2 ≤ 2 * a * d + 16 * (Λ * r ^ 2) := by
    rw [hr, mul_div_cancel₀ _ hΛ.ne']
    linarith
  have main : d * Λ ≤ 2 * a + 4 * r * Λ := by
    by_contra! hlt
    have hFourRLeD : 4 * r ≤ d := by nlinarith
    have d0 : 0 < d := by nlinarith
    nlinarith [mul_lt_mul_of_pos_left hlt d0,
      mul_le_mul_of_nonneg_left hFourRLeD (by positivity : 0 ≤ 4 * r * Λ)]
  rw [div_add' _ _ _ hΛ.ne', le_div_iff₀ hΛ]
  linarith

end Metric

variable {X : Type} [MetricSpace X] [CompleteCATZeroSpace X] [MulAction (finiteRenamingGroup CoordSlot) X]
  [IsIsometricSMul (finiteRenamingGroup CoordSlot) X]
  (fix : (MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X).Nonempty)
include fix

theorem proj_fixedPoints_mem (Z : ConfigPartition CoordSlot) (p : X) : proj (renamingFixedPoints X Z) p ∈ renamingFixedPoints X Z :=
  proj_mem (renamingFixedPoints_closed_convex fix Z) p

theorem dist_proj_fixedPoints_le_add (Z : ConfigPartition CoordSlot) (p q : X) :
    dist p (proj (renamingFixedPoints X Z) p) ≤ dist p q + dist q (proj (renamingFixedPoints X Z) q) :=
  (dist_proj_le (renamingFixedPoints_closed_convex fix Z) p (proj_fixedPoints_mem fix Z q)).trans (dist_triangle _ _ _)

theorem dist_sq_proj_agreeOn_inf_le_sum {β : Type} (J : β → Finset CoordSlot) (p : X) {s : Finset β} (hs : s.Nonempty) :
    dist p (proj (renamingFixedPoints X (agreeOn (s.inf' hs J))) p) ^ 2 ≤
      ∑ i ∈ s, dist p (proj (renamingFixedPoints X (agreeOn (J i))) p) ^ 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i s hi hs ih =>
    rw [Finset.inf'_cons hs, Finset.sum_cons, Finset.inf_eq_inter]
    exact (dist_sq_proj_inter_le_add fix _ _ p).trans (add_le_add le_rfl ih)

omit fix in
theorem inf_biUnion_erase_eq_empty {β : Type} [Fintype β] [DecidableEq β] [Nonempty β] {I : β → Finset CoordSlot}
    (hI : Pairwise fun i j => Disjoint (I i) (I j)) :
    Finset.univ.inf' Finset.univ_nonempty (fun i => (Finset.univ.erase i).biUnion I) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
  have all : ∀ i, ∃ j, j ≠ i ∧ n ∈ I j := fun i => by
    simpa using Finset.mem_of_subset (Finset.inf'_le _ (Finset.mem_univ i)) hn
  obtain ⟨j, -, hj⟩ := all (Classical.arbitrary β)
  obtain ⟨k, hkj, hk⟩ := all j
  exact Finset.disjoint_left.1 (hI hkj) hk hj

theorem exists_near_maximizer_near_fixedPoint {β : Type} [Fintype β] [DecidableEq β] [Nonempty β]
    {I : β → Finset CoordSlot} (hI : Pairwise fun i j => Disjoint (I i) (I j)) {𝓕 : Set X}
    (ne : 𝓕.Nonempty) {π : X → X}
    (smul_mem : ∀ g : finiteRenamingGroup CoordSlot, ∀ y ∈ 𝓕, g • y ∈ 𝓕) (hEquivariant5 : ∀ (g : finiteRenamingGroup CoordSlot) y, π (g • y) = g • π y)
    {Λ ε a : ℝ} (hΛ : 0 < Λ) (hε : 0 < ε) (ha : 0 ≤ a) {Ψ : Finset β → X → ℝ}
    (hMaximizer : ∀ s, MidpointBound 𝓕 π Λ ε (Ψ s))
    (inv : ∀ s, ∀ g ∈ diagonal_equalizer_stable (agreeOn (s.biUnion I)), ∀ y ∈ 𝓕, Ψ s (g • y) = Ψ s y)
    (distBound2 : ∀ i, ∀ y ∈ 𝓕, ∀ z ∈ 𝓕, (Ψ .univ y - Ψ (Finset.univ.erase i) y) -
      (Ψ .univ z - Ψ (Finset.univ.erase i) z) ≤ a * dist (π y) (π z)) :
    ∃ y ∈ 𝓕, (∀ z ∈ 𝓕, Ψ .univ z ≤ Ψ .univ y + ε) ∧ ∃ q ∈ MulAction.fixedPoints (finiteRenamingGroup CoordSlot) X,
      dist (π y) q ^ 2 ≤ Fintype.card β * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2 := by
  obtain ⟨y, hy⟩ := (hMaximizer .univ).exists_sharpApproxMaximizer ne hε
  have hProjDistBound : ∀ i, dist (π y) (proj (renamingFixedPoints X (agreeOn ((Finset.univ.erase i).biUnion I))) (π y)) ≤
      2 * a / Λ + 8 * √(ε / Λ) := fun i => by
    obtain ⟨y', hy'⟩ := (hMaximizer (Finset.univ.erase i)).exists_sharpApproxMaximizer ne hε
    have orbit := dist_proj_le_of_displacement_le fix (agreeOn ((Finset.univ.erase i).biUnion I)) (π y')
      (4 * √(ε / Λ)) fun g hg => by
        rw [← hEquivariant5, dist_comm]
        exact hy'.dist_le_of_equal_value hΛ (smul_mem g y' hy'.mem) (inv _ g hg y' hy'.mem)
    linarith [dist_proj_fixedPoints_le_add fix (agreeOn ((Finset.univ.erase i).biUnion I)) (π y) (π y'),
      hy.dist_le2 hy' hΛ hε.le ha (distBound2 i y hy.mem y' hy'.mem)]
  refine ⟨y, hy.mem, hy.le, proj (renamingFixedPoints X (agreeOn ∅)) (π y), ?_, ?_⟩
  · rw [← renamingFixedPoints_agreeOn_empty]
    exact proj_fixedPoints_mem fix _ _
  have hErasedUnionProj := dist_sq_proj_agreeOn_inf_le_sum fix (fun i => (Finset.univ.erase i).biUnion I) (π y) Finset.univ_nonempty
  rw [inf_biUnion_erase_eq_empty hI] at hErasedUnionProj
  refine hErasedUnionProj.trans ((Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hProjDistBound i) 2).trans ?_)
  simp

end MidpointSplitting
end AuxiliaryTheory
