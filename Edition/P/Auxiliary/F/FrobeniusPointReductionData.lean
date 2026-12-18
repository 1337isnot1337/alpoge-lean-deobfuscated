/- Reading edition
Defines reduction data from a rational equivariant model to one over K. Requires
a monotone reduction preserving sizes, finitely adapted steps, actions and block
sums. The matrix-image inclusion has defect bounded by the place embedding.
-/

module

public import P.Auxiliary.F.FullLocalFrobeniusLifts
public import P.Auxiliary.G.GlobalArithmeticModelStructure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

structure FrobeniusPointReduction (A : EquivariantModel ℚ) {T : Closed2} (b : PlaceEmbedding A.M T) (K : Type) [Field K] where
  res : EquivariantModel K
  red : ∀ {ι : Type} [Fintype ι], A.M.Sub ι →o res.M.Sub ι
  dim_red : ∀ {ι} [Fintype ι] (S : A.M.Sub ι), FiniteRankModel.relativeDimension (M := res.M) (red S) = FiniteRankModel.relativeDimension S
  redStep : ∀ (x : PartitionPath CoordSlot) a, x.IsFinitelyAdapted → red ((A.F x).step a) = (res.F x).step a
  map_renaming_eq_action : ∀ g ι [Fintype ι] (S : A.M.Sub ι), red ((A.act.hom g).app ι S) = (res.act.hom g).app ι (red S)
  red_blockSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
    red (S.blockSum S' : A.M.Sub (ι ⊕ κ)) = (red S).blockSum (red S')
  red_map_bounds : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    (red S).map (intMatrixCast _ t) ≤ red (S.map (intMatrixCast ℚ t)) ∧
    res.M.rel (red (S.map (intMatrixCast ℚ t))) ((red S).map (intMatrixCast _ t)) ≤
      T.rel (b.placeImage (S.map (intMatrixCast ℚ t))) ((b.placeImage S).map t)

end AuxiliaryTheory
