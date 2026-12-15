/- Reading edition
Bounds the relative distance of block sums in closed submodule systems and proves that
direct splittings and their associated splitting and finite-distance sublattices are
closed under block sums.
-/

module
public import P.ZeroEstimates.S.SplittingSublatticeScaling
public import P.Auxiliary.K.KroneckerReindexAndBlockLemmas

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace DirectSplittingBlockSum

theorem rel_blockSum_le_add (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (A A' : T.Sub ι) (C C' : T.Sub κ) :
    T.rel (A.blockSum C) (A'.blockSum C') ≤ T.rel A A' + T.rel C C' := by
  rw [SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap]
  refine (rel_inf_right_le3 _ _ _).trans (add_le_add ?_ ?_)
  · exact (rel_mono_left2 inf_le_left _).trans (MeasuredSystem.rel_comap_le _ _ _ _)
  · exact (rel_mono_left2 inf_le_right _).trans (MeasuredSystem.rel_comap_le _ _ _ _)

open Classical in
theorem directSplitting_sum_eq_blockSum {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (actionData2 : ScalarInvariantTransfer T ω f) (B : DirectSplitting T ω f)
    (ι κ : Type) [Fintype ι] [Fintype κ] :
    B.u (ι ⊕ κ) = ((B.u ι).blockSum (B.u κ)).map (equivMatrixInt (Equiv.sumProdDistrib ι κ D).symm) := by
  rw [← actionData2.J_directSplitting_pow B (ι ⊕ κ), SubobjectBounds.pow_sum_eq_block_sum, actionData2.mapUnion, actionData2.J_directSplitting_pow, actionData2.J_directSplitting_pow]

end DirectSplittingBlockSum

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {actionData2 : ScalarInvariantTransfer T ω f} {B : DirectSplitting T ω f}

theorem blockSum_mem_splittingSublattice {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ S ∈ supportedSublattice actionData2 B ι, ∀ S' ∈ supportedSublattice actionData2 B κ,
    S.blockSum S' ∈ supportedSublattice actionData2 B (ι ⊕ κ) := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [actionData2.mapUnion]
  · exact T.mapMem _ _ (T.sumMem _ hS.1 _ hS'.1)
  · have h := hS.2.add hS'.2
    rw [add_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
    dsimp only
    rw [DirectSplittingBlockSum.directSplitting_sum_eq_blockSum actionData2 B ι κ, Closed2.shift_map _ _ (T.sumMem _ B.u_mem_class _ B.u_mem_class),
      Closed2.shift_blockSum _ B.u_mem_class B.u_mem_class]
    exact (MeasuredSystem.rel_map_le _ _ _ _).trans (DirectSplittingBlockSum.rel_blockSum_le_add T _ _ _ _)

theorem blockSum_mem_finiteRelSublattice {ι κ : Type} [Fintype ι] [Fintype κ] : ∀ A ∈ finiteRelSublattice actionData2 B ι, ∀ A' ∈ finiteRelSublattice actionData2 B κ,
    A.blockSum A' ∈ finiteRelSublattice actionData2 B (ι ⊕ κ) := by
  intro A hA A' hA'
  refine ⟨blockSum_mem_splittingSublattice A hA.1 A' hA'.1, ?_⟩
  rw [actionData2.mapUnion, DirectSplittingBlockSum.directSplitting_sum_eq_blockSum actionData2 B ι κ]
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, hA'.2⟩)
    ((MeasuredSystem.rel_map_le _ _ _ _).trans (DirectSplittingBlockSum.rel_blockSum_le_add T _ _ _ _))

end SplittingSublattice

end ZeroEstimates.Field
