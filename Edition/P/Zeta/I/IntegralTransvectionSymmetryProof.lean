/- Reading edition
Shows integer transvection matrices commute with integer ring casts and induce invertible
linear equivalences on vectors, proving integral transvection label symmetry for frame
maps over Witt vectors.
-/

module

public import P.Zeta.L.LabelSymmetryStatementDefinitions
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.CoordinateModels.C.ControlledApproximationOfFiltrations
public import P.Auxiliary.D.DimensionTheoryOfMeasuredSystems
public import P.Auxiliary.L.LatticeOperationsOnSubmoduleSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates ZetaTheory.WittFrameConstruction

private theorem map_int_cast_transvection {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] (a b : B) (c : ℤ) :
    (Matrix.transvection a b c).map (Int.cast : ℤ → R) = Matrix.transvection a b (c : R) := by
  ext i j
  simp only [Matrix.transvection, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

private def transvectionMulVecEquiv {B R : Type} [Fintype B] [DecidableEq B] [CommRing R] {a b : B} (hab : a ≠ b) (c : R) :
    (B → R) ≃ (B → R) where
  toFun v := (Matrix.transvection a b c).mulVec v
  invFun v := (Matrix.transvection a b (-c)).mulVec v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, neg_add_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.transvection_mul_transvection_same a b hab, add_neg_cancel,
      Matrix.transvection_zero, Matrix.one_mulVec]

theorem int_transvection_label_symmetry : IntTransvectionLabelSymmetry := by
  intro p _ _ W n ζ ξ κ _ _ _ hξ B _ _ a b c hab
  refine ⟨by rw [Matrix.det_transvection_of_ne a b hab]; exact isUnit_one, ?_⟩
  intro Z I τ _ _ L x hX hL
  have hE : Uniform2 (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) := by
    have key : (fun ω α => ∑ β, ((Matrix.transvection a b c : Matrix B B ℤ) α β : ZMod (p ^ n)) * Z β ω) =
        fun ω => transvectionMulVecEquiv hab (c : ZMod (p ^ n)) fun α => Z α ω := by
      funext ω α
      show _ = (Matrix.transvection a b (c : ZMod (p ^ n))).mulVec _ α
      rw [← map_int_cast_transvection]
      rfl
    rw [key]
    exact Locality.nondegenerate_comp_equiv hX _
  have hMapEqSelf : ∀ y, CoordinateModels.mapFilt (FiniteRankModel.PreservesDim.id2 W.M) y = y := fun y => rfl
  refine ⟨_, hE, fun ε hε => ⟨SubmoduleModel.Hom.id2 _, SubmoduleModel.Hom.id2 _, FiniteRankModel.PreservesDim.id2 _, FiniteRankModel.PreservesDim.id2 _,
    fun y => by rw [hMapEqSelf, hMapEqSelf], fun i => ?_⟩⟩
  have hp := hξ.pull Z _ (L i) (x i) hX hE (hL i)
  rw [map_int_cast_transvection] at hp
  rw [hMapEqSelf]
  convert CoordinateModels.ControlledApprox.refl2 (ξ Z (L i * Matrix.transvection a b (c : WittRing2 p)) (x i)) hε.le using 2

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
