/- Reading edition
Defines local realizations at a prime with an equivariant action and place embedding
compatible with Frobenius lifts, proving their existence for every prime and compatibility
of actions.
-/

module
public import P.Auxiliary.F.FullRealizationEquivariantModel
public import P.Auxiliary.A.AdaptedPathRealizationIdentities
public import P.Auxiliary.P.PlaceEmbeddingOfLatticeSystems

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
  act_compat : ∀ (g : finiteRenamingGroup CoordSlot) x, x.IsFinitelyAdapted → act.app g (R.U x) = R.U (x.move g.1)
  placeEmbedding : PlaceEmbedding Z.M R.T
  place_step_eq : ∀ x b, x.IsFinitelyAdapted → placeEmbedding.placeImage ((Z.F x).step b) = R.upperRay x b

theorem range_labeled_eq_image : Set.range (stepAt PartitionPath.IsFinitelyAdapted Z.F) = stepSet PartitionPath.IsFinitelyAdapted Z.F := by
  ext U
  constructor
  · rintro ⟨⟨⟨x, hx⟩, a⟩, rfl⟩
    exact ⟨x, a, hx, rfl⟩
  · rintro ⟨x, a, hx, rfl⟩
    exact ⟨(⟨x, hx⟩, a), rfl⟩

theorem nonempty_local_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : Nonempty (Z.Local2 ℓ) := by
  have hu : NestedPowerBound PartitionPath.IsFinitelyAdapted Z.J (Z.Δ ℓ) := ⟨Z.model.primeDefects.prime_functional_axioms ℓ hℓ, Z.model.primeDefects.le ℓ hℓ⟩
  obtain ⟨R⟩ := nonempty_realization chainClosure_reachable Z.model hu
  obtain ⟨act, hact⟩ := R.exists_lifted_group_action chainClosure_reachable hu.additionLawsExistIff
  have hp := Z.adapted_delta_condition_of_realization hℓ R
  obtain ⟨b, hb⟩ := exists_placeEmbedding_of_rank_eq Z.M Z.rep.mass R.T (stepAt PartitionPath.IsFinitelyAdapted Z.F)
    (fun p => R.upperRay p.1.1 p.2) (by rw [range_labeled_eq_image]; exact Z.gen)
    (fun p => (R.upper_ray_saturated_and_growth chainClosure_reachable hu.additionLawsExistIff hp p.1.2 p.2).1)
    ⟨(⟨PartitionPath.zeroPath, chainClosure_reachable.zero⟩, 0), by simp [stepAt, Z.rep.zero, Filtration2.zero_step],
      by simp [R.upper_ray_top_path chainClosure_reachable hu.additionLawsExistIff hp]⟩
    (fun v a => Z.upperRay_span_growth_eq_columnSpan_dim hℓ R v (fun i => (a i).1.1) (fun i => (a i).2) (fun i => (a i).1.2))
  exact ⟨{ R := R, act := act, act_compat := hact, placeEmbedding := b, place_step_eq := fun x c hx => hb (⟨x, hx⟩, c) }⟩

namespace Local2
variable {Z} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ)
include hℓ
theorem place_tree_compatible : D.R.T.isPadicScaling ℓ := D.R.place_tree_compatible hℓ chainClosure_reachable Z.model
theorem action_frobenius_lift_comm (g : finiteRenamingGroup CoordSlot) {ι : Type} [Fintype ι] (S : Z.M.Sub ι) :
    D.act.app g (D.placeEmbedding.placeImage S) = D.placeEmbedding.placeImage ((Z.toEquivariantModel2.act.hom g).app ι S) := by
  refine D.placeEmbedding.action_frobenius_lift_comm Z.rep.mass Z.toEquivariantModel2.act Z.toEquivariantModel2.hActDim D.act Z.gen ?_ g S
  rintro g U ⟨x, c, hx, rfl⟩
  have hu : NestedPowerBound PartitionPath.IsFinitelyAdapted Z.J (Z.Δ ℓ) := ⟨Z.model.primeDefects.prime_functional_axioms ℓ hℓ, Z.model.primeDefects.le ℓ hℓ⟩
  rw [D.place_step_eq x c hx]
  erw [Z.toEquivariantModel2.act_filtration_step g x c hx]
  exact (D.R.upper_ray_equivariant chainClosure_reachable hu.additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R) D.act D.act_compat g hx c).trans
    (D.place_step_eq _ c (chainClosure_reachable.move hx g.2)).symm
end Local2
end Full2

end AuxiliaryTheory
