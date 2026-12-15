/- Reading edition
Decomposes relative size along an integer matrix into image and kernel contributions and
proves invariance under matrices admitting a left inverse.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices
public import P.Auxiliary.R.RelativeSizeCalculusDimension

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory

variable {T : Closed2} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_eq_rel_map_add_rel_kernel (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).comap2 t) (Y ⊓ (⊥ : T.Sub κ).comap2 t) := by
  rw [T.toMeasuredSystem.rel_eq_rel_map_add_rel_kernel t h]
  congr 1
  refine T.toMeasuredSystem.rel_eq_of_inf_eq ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem rel_map_eq [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.toMeasuredSystem.rel_map_eq h X Y

end ZeroEstimates.Field.SlopeEstimates
