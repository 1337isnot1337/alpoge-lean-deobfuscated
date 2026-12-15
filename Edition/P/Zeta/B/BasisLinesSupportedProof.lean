/- Reading edition
Shows that extended representations of shifted basis lines and basis points equal explicit
evaluations and are supported on the single renamed coordinate attached to that basis
index.
-/

module

public import P.Zeta.S.SwapRenamingOrbitInterfaces
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.CoordinateModels.D.DigitSplitOutsideOutputs
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.CoordinateModels.L.LowBlocksTamenessAndLogIndices

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace BasisLinesSupported
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem extended_rep_basis_linear_combo_eq_G (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k) = S.G (indicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) := by
  rw [S.extendedRep_of_fg (linePoint_fg _ k), S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image hk]

theorem extended_rep_basis_linear_combo_supported (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (indicatorWeight U) lam ι (linearCombo (basisVector i : LevelVector p m) k)) := by
  rw [extended_rep_basis_linear_combo_eq_G S ok ι i hk]
  exact ((S.up_symmetric ok.pf hk).eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis).supported_on_of_depends_on (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))

end BasisLinesSupported

theorem basis_lines_supported : BasisLinesSupported := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨BasisLinesSupported.extended_rep_basis_linear_combo_supported S ok ι i hk, ?_⟩
  rw [toFamily2, ← linePoint_full]
  exact BasisLinesSupported.extended_rep_basis_linear_combo_supported S ok ι i le_rfl

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
