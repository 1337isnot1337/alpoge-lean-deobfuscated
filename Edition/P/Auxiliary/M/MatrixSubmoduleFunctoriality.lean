/- Reading edition
Shows how column images and row preimages interact with matrix multiplication, horizontal
concatenation, identity matrices, and homomorphisms of submodule systems.
-/

module

public import P.Auxiliary.T.TaggedMatrixRanksAndRealizations
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMaps

@[expose] public section

open Matrix Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization
open SubmoduleModel SubmoduleModel.Sub

variable {M N : SubmoduleModel.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem span_map_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (sigmaMatrices q U).map p = sigmaMatrices (p * q) U := by
  unfold sigmaMatrices
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.map_sup2 p) (Sub.map_bot2 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.map_map2 p _ (U i)

theorem span_fromCols (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    sigmaMatrices (fromCols q q') (Sum.elim U U') = sigmaMatrices q U ⊔ sigmaMatrices q' U' := by
  unfold sigmaMatrices
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem span_one [DecidableEq κ] (K : κ → M.Sub Unit) :
    sigmaMatrices (1 : Matrix κ κ ℚ) K = importedIteratedJumpAckermannBound (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine inf_comap_le_of_sum_eq_one (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.mapVector (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem comap_row_preimage (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (importedIteratedJumpAckermannBound p K).comap2 q = importedIteratedJumpAckermannBound (p * q) K := by
  unfold importedIteratedJumpAckermannBound
  rw [Finset.apply_inf_eq_inf_comp (Sub.comap2 q) (Sub.comap_inf2 q) (Sub.comap_top2 q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.comap_comap2 _ q (K i)

theorem hom_column_image (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (sigmaMatrices q U) = sigmaMatrices q (φ.app Unit ∘ U) := by
  unfold sigmaMatrices
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.mapCompat _ _

theorem app_replicate (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (importedIteratedJumpAckermannBound p K) = importedIteratedJumpAckermannBound p (φ.app Unit ∘ K) := by
  unfold importedIteratedJumpAckermannBound
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.comapComm _ _

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
