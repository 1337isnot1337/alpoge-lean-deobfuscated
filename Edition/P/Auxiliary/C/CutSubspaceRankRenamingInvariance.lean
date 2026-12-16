/- Reading edition
For IsPosAdapted paths in a PartitionFiltrationModel realization, local renaming
preserves relative rank of span2 cut subspaces modulo zeroPath kernel via pullbacks.
-/

module

public import P.Auxiliary.A.AdmissiblePartitionPathOperations
public import P.Auxiliary.M.MatrixRankModelsAndRayInfima
import P.Auxiliary.C.ColumnImagesAndRelativeDimension

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.FiltrationRealization
open SubmoduleModel.Sub

def tagOrderMap {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem rel_sigma_cutSubspace_move {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)}
    (h : PartitionFiltrationModel r) (ρ : RankRealization r) {ι σ : Type} [Fintype ι]
    [Fintype σ] (v : Matrix σ ι ℚ) {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsPosAdapted) (b : ι → ℝ)
    {g : Equiv.Perm (Config BinaryIndex)} (hg : IsLocalRenaming g) :
    ρ.M.rel ((span2 v fun i => cutSubspace ρ ((x i).move g) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩)) =
      ρ.M.rel ((span2 v fun i => cutSubspace ρ (x i) 0 (b i)) ⊔ pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩))
        (pow σ (ρ.K ⟨PartitionPath.zeroPath, 0⟩)) := by
  let val : Tag {y : PartitionPath BinaryIndex // y.IsPosAdapted} →o Tag (PartitionPath BinaryIndex) := tagOrderMap Subtype.val
  let moveMap : Tag {y : PartitionPath BinaryIndex // y.IsPosAdapted} →o Tag (PartitionPath BinaryIndex) :=
      tagOrderMap fun y => y.1.move g
  let k₀ : Tag {y : PartitionPath BinaryIndex // y.IsPosAdapted} := ⟨⟨PartitionPath.zeroPath, (admissible_zeroPath ∅).1⟩, 0⟩
  have steps := PartitionRankIntegral.corresponding_span2_sup v fun i =>
      (ρ.pull val val).ray_cuts_correspond (ρ.pull moveMap moveMap) k₀
    (fun y => ⟨scaleOrTop (x i) y, isPosAdapted_scaleOrTop (hx i) y⟩) 0 (b i)
  have hMoveEq := RankRealization.CorrespondingSubmodules.rel_eq_mul_of_rank_eq_mul (c := 1) (fun b a m =>
      (h.move (val ∘ b) (val ∘ a) m g (fun k => (b k).c.2)
    (fun i => (a i).c.2) hg).trans (one_mul _).symm) steps (PartitionRankIntegral.corresponding_pow_kernel k₀)
  rw [ENNReal.coe_one, one_mul] at hMoveEq
  refine Eq.trans ?_ hMoveEq
  change _ = ρ.M.rel ((span2 v fun i => ρ.cut2 ⟨PartitionPath.zeroPath.move g, 0⟩ (fun y => (scaleOrTop (x i) y).move g) 0 (b i)) ⊔
    pow σ (ρ.K ⟨PartitionPath.zeroPath.move g, 0⟩)) (pow σ (ρ.K ⟨PartitionPath.zeroPath.move g, 0⟩))
  simp only [move_zero_path, ← scale_move]

end AuxiliaryTheory.PlanarValuation.FiltrationRealization
