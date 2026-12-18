/- Reading edition
Identifies extended representations of basis line points and proves that these
representations and the full basis family are supported on a single shifted name.
-/

import P.NumberFields.S.SwapBasedOrbitLineRenamingPart2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels
    ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel
    WeightedSupportSystem Core)

namespace BasisLinesSupported
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : WindowWeightScheme D) {U : Set ℝ}
  {lam : ℝ≥0}

theorem extendedRep_basisLine_eq_G (ok : withinBounds p (identityIndicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i : ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule (basisVector i : LevelVector p m) k) =
        S.G (identityIndicatorWeight U) (m + 1) k (coordForm ι (basisVector i : LevelVector p m)) := by
  rw [S.extendedRep_of_fg (linePoint_fg _ k), S.finiteBlockFiltration_linePoint ok.pf basisVector_isPrimitive hk]

theorem extendedRep_basisLine_supported (ok : withinBounds p (identityIndicatorWeight U) lam) {m : ℕ} (ι : ℕ ↪ ℕ) (i :
    ℕ) {k : ℕ} (hk : k ≤ m + 1) :
    PrimeCoordinates.SupportedOn {pairIndex p m ι i} (S.extendedRep (identityIndicatorWeight U) lam ι (cyclicSubmodule
        (basisVector i : LevelVector p m) k)) := by
  rw [extendedRep_basisLine_eq_G S ok ι i hk]
  exact ((S.up_symmetric ok.pf hk).eqv.invariant_of_uniform nondegenerate_basis).supported_on_of_depends_on
      (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))

end BasisLinesSupported

theorem basis_lines_supported : BasisLinesSupported := by
  intro p _ _ W _ D S U lam m _ _ ok ι i k hk
  refine ⟨BasisLinesSupported.extendedRep_basisLine_supported S ok ι i hk, ?_⟩
  rw [spanSingleton, ← linePoint_full]
  exact BasisLinesSupported.extendedRep_basisLine_supported S ok ι i le_rfl

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
