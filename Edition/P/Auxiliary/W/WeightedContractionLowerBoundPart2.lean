/- Reading edition
Proves that a uniform planar-valuation lower bound across surjective node placements
yields, for any positive ε, a nonzero binary-weighted contraction of a tensor power with
valuation at least ν(s - ε).
-/

module

public import P.Auxiliary.D.DecoratedTensorPowerConstructionPart2
import P.Auxiliary.T.TensorPowerGrowthInfimumBoundsPart2
import P.Auxiliary.L.LabelAttachmentCostBoundsPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W]
  [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem exists_pow_eval_lower_bound (F : Flat) [Nonempty V] {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → EuclideanPlane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane),
      Function.Surjective node →
      s + (∑ b, halfSupportIntegral2 (nodePositions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (mkLabeled (T.exposeGrades node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧
      (T.scale2 ν).weightedContraction u θ ≠ 0 ∧ ν * (s - ε) ≤ F.val (mkLabeled ((T.scale2 ν).weightedContraction u θ) y) := by
  rcases (halfSupport_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, hNonzero, hle⟩ := exists_binary_eval_near_hull_value F h0 hy hε
    exact ⟨ν, hν, u, θ, hθ, hNonzero, le_trans (by gcongr; exact GradedTensorGrowth.le_infimum_of_all_node_bounds F h0 hy h) hle⟩
  inhabit V
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := ⟨y default, funext fun v => dist_le_zero.1 <|
    (dist_le_halfPerimeter (Set.finite_range y).isBounded ⟨v, rfl⟩ ⟨default, rfl⟩).trans (halfSupport_eq_halfPerimeter y ▸ hy).ge⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  rw [sum_eq_zero fun b _ => by
    rw [nodePositions, (show {a | id a = b}.Nonempty from ⟨b, rfl⟩).image_const, halfPerimeter_singleton],
    zero_mul, add_zero, F.preservesRelation2 _ _ fun u v => by cases u <;> cases v <;> rfl] at hs
  obtain ⟨u, θ, hθ, hNonzero⟩ := GradedTensorGrowth.exists_binary_nonzero_specialization (TensorPowers.tensorPow_ne_zero h0 1)
  refine ⟨1, one_pos, u, θ, hθ, hNonzero, ?_⟩
  rw [F.preservesRelation2 _ _ fun _ _ => rfl, Nat.cast_one, one_mul]
  linarith

end AuxiliaryTheory.PlanarValuation
