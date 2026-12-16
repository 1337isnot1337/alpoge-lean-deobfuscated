/- Reading edition
For nonempty V, T ≠ 0, and s + ∑ halfSupportIntegral2(nodePositions) log |W| ≤
F.val on surjective node maps, each ε > 0 gives ν > 0 and a nonzero 0-1 contraction
of the ν-th tensor power with F.val ≥ ν(s − ε), by hull growth or constant y.
-/

module

public import P.Auxiliary.G.GradedTensorPowerGrowthWitness
import P.Auxiliary.G.GradedValuationInfimumBound

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {B Z W V A : Type} {X : V → Type} [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V]
  [DecidableEq V] [∀ v, Fintype (X v)] [Fintype A] [DecidableEq A]

theorem exists_pow_eval_lower_bound (F : Flat) [Nonempty V] {T : GradedTensor B Z W V X} (h0 : T ≠ 0) (y : V → EuclideanPlane) (s : ℝ)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] (node : A → B) (pos : A → EuclideanPlane), Function.Surjective node →
      s + (∑ b, halfSupportIntegral2 (nodePositions node pos b)) * Real.log (Fintype.card W) ≤
        F.val (mkLabeled (T.exposeGrades node) (Sum.elim y pos)))
    {ε : ℝ} (hε : 0 < ε) : ∃ ν > 0, ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ (T.tensorPow ν).weightedContraction u θ ≠ 0 ∧
      ν * (s - ε) ≤ F.val (mkLabeled ((T.tensorPow ν).weightedContraction u θ) y) := by
  rcases (halfSupport_nonneg y).lt_or_eq with hy | hy
  · obtain ⟨ν, hν, u, θ, hθ, hNonzero, hNearHullLe⟩ := exists_binary_eval_near_hull_value F h0 hy hε
    refine ⟨ν, hν, u, θ, hθ, hNonzero, le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg ν)) hNearHullLe⟩
    linarith [GradedTensorGrowth.le_infimum_of_all_node_bounds F h0 hy h]
  obtain ⟨p, rfl⟩ : ∃ p, y = fun _ => p := by
    refine ⟨y (Classical.arbitrary V), funext fun v => dist_le_zero.1 ?_⟩
    rw [hy, halfSupport_eq_halfPerimeter]
    exact dist_le_halfPerimeter (Set.finite_range y).isBounded ⟨_, rfl⟩ ⟨_, rfl⟩
  have hs := h B id (fun _ => p) Function.surjective_id
  have hConstImageSingleton : ∀ b : B, nodePositions id (fun _ => p) b = {p} := fun b =>
    Set.Nonempty.image_const (s := {a | id a = b}) ⟨b, rfl⟩ p
  rw [F.constLabel_zero _ _ (by rintro (_ | _) (_ | _) <;> rfl)] at hs
  simp only [hConstImageSingleton, halfPerimeter_singleton, sum_const_zero, zero_mul, add_zero] at hs
  obtain ⟨u, θ, hθ, hNonzero⟩ := GradedTensorGrowth.exists_binary_nonzero_specialization (GradedTensorGrowth.tensorPow_ne_zero h0 1)
  exact ⟨1, one_pos, u, θ, hθ, hNonzero, le_trans (by simp only [Nat.cast_one]; linarith) (F.nonneg2 _)⟩

end AuxiliaryTheory.PlanarValuation
