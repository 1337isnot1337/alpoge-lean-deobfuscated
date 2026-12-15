/- Reading edition
Proves that renamings act compatibly on extended representations of primitive lines,
rewriting the renamed line as an evaluation at the renamed coordinate form.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.R.RestrictedCoordinateForms

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

private theorem smul_extended_rep_eq_G_rename {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
    {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (ok : withinBounds p (indicatorWeight U) lam) (ι : ℕ ↪ ℕ) (h : finiteRenamingGroup) {a : LevelVector p m} (ha : IsPrimitive2 a)
    {j : ℕ} (hj : j ≤ m + 1) :
    h • S.extendedRep (indicatorWeight U) lam ι (linearCombo a j) = S.G (indicatorWeight U) (m + 1) j (rename2 h (coordForm ι a)) := by
  rw [S.extendedRep_of_fg (linePoint_fg a j), S.finiteBlockFiltration_linePoint ok.pf ha hj, (S.up_symmetric ok.pf hj).eqv h _ (nondegenerate_of_primitive ha)]

theorem primitive_linear_combo_renaming : PrimitiveLinearComboRenaming := by
  intro p _ _ W _ D S U lam m _ _ ok ι h a a' j ha ha' hj hIndex
  rw [smul_extended_rep_eq_G_rename S ok ι h ha hj, hIndex]
  exact ((one_smul _ _).symm.trans (smul_extended_rep_eq_G_rename S ok ι 1 ha' hj)).symm

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
