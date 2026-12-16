/- Reading edition
A local model realizes the path functional, lifts finite coordinate permutations and
embeds finitely adapted steps as upper rays. For prime ℓ, rank equality on these steps
gives existence. The model has ℓ-adic scaling and the embedding respects the action.
-/

module

public import P.Auxiliary.E.EquivariantModelFromFullData
public import P.Auxiliary.A.AdaptedPathRealizationsAndGrowth
public import P.Auxiliary.P.PlaceEmbeddingFromRankData

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

namespace Full2
variable (Z : Full2)

structure Local2 (ℓ : ℕ) where
  R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ)
  act : R.T.GroupAction2 (finiteRenamingGroup CoordSlot)
  act_on_move : ∀ (g : finiteRenamingGroup CoordSlot) x, x.IsFinitelyAdapted → act.app g (R.U x) = R.U (x.move g.1)
  placeEmbedding : PlaceEmbedding Z.M R.T
  step_eq_of_adapted : ∀ x b, x.IsFinitelyAdapted → placeEmbedding.placeImage ((Z.F x).step b) = R.upperRay x b

theorem range_labeled_eq_image : Set.range (stepAt PartitionPath.IsFinitelyAdapted Z.F) = stepSet PartitionPath.IsFinitelyAdapted Z.F := by
  ext U
  exact ⟨fun ⟨p, h⟩ => ⟨p.1.1, p.2, p.1.2, h.symm⟩, fun ⟨x, a, hx, h⟩ => ⟨(⟨x, hx⟩, a), h.symm⟩⟩

theorem nonempty_local_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local2 ℓ) := by
  have hf := Z.model.dominates_at_prime hℓ
  obtain ⟨R⟩ := nonempty_realization finite_support_chain_closure Z.model hf
  obtain ⟨a, ha⟩ := R.exists_lifted_group_action finite_support_chain_closure hf.functional_axioms
  have hp := Z.satisfiesHingeLaw_delta_of_realization hℓ R
  obtain ⟨b, hb⟩ := exists_placeEmbedding_of_rank_eq Z.M Z.rep.mass R.T (stepAt PartitionPath.IsFinitelyAdapted Z.F) (fun p =>
      R.upperRay p.1.1 p.2)
    (fun ι _ => by rw [Z.range_labeled_eq_image]; exact Z.gen ι)
    (fun p => (R.upper_ray_saturated_and_growth finite_support_chain_closure hf.functional_axioms hp p.1.2 p.2).1)
    ⟨(⟨_, finite_support_chain_closure.zero⟩, 0), by
      change (Z.F PartitionPath.zeroPath).step 0 = ⊤
      rw [Z.rep.zero]
      exact if_pos le_rfl, (R.upper_ray_zero_path finite_support_chain_closure hf.functional_axioms hp 0).trans (if_pos le_rfl)⟩
    fun v a => Z.upperRay_span_growth_eq_columnSpan_dim hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) fun i => (a i).1.2
  exact ⟨⟨R, a, ha, b, fun x β hx => hb (⟨x, hx⟩, β)⟩⟩

namespace Local2
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ
theorem is_padic_scaling : D.R.T.isPadicScaling ℓ := D.R.is_padic_scaling hℓ finite_support_chain_closure Z.model
theorem act_placeImage_comm (g : finiteRenamingGroup CoordSlot) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.placeEmbedding.placeImage S) = D.placeEmbedding.placeImage ((Z.toEquivariantModel2.act.hom g).app ι S) := by
  refine D.placeEmbedding.act_placeImage_comm Z.rep.mass Z.toEquivariantModel2.act Z.toEquivariantModel2.hActDim D.act Z.gen ?_ g S
  rintro g _ ⟨x, b, hx, rfl⟩
  have e : (Z.toEquivariantModel2.act.hom g).app Unit ((Z.F x).step b) = (Z.F (x.move g.1)).step b :=
    Z.toEquivariantModel2.act_filtration_step g x b hx
  refine Eq.trans ?_ (congrArg D.placeEmbedding.placeImage e).symm
  rw [D.step_eq_of_adapted x b hx, D.step_eq_of_adapted _ b (hx.move g.2)]
  exact D.R.upper_ray_equivariant finite_support_chain_closure (Z.model.dominates_at_prime hℓ).functional_axioms
      (Z.satisfiesHingeLaw_delta_of_realization hℓ D.R) D.act D.act_on_move g hx b
end Local2
end Full2

end AuxiliaryTheory
