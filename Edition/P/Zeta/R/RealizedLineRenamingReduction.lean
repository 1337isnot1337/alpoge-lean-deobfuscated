/- Reading edition
Shows renaming acts invertibly on coordinate data and reduces realized line renaming
compatibility to the general orbit line renaming compatibility statement.
-/

module

public import P.Zeta.O.OrbitLineAndTaggedTransportStatements
public import P.Zeta.G.GeometricLimitCompleteness
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace RealizedLineCompatibilityOfRenaming

theorem rename_mul {Γ : Type} (a b : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 (a * b) Z = rename2 a (rename2 b Z) := by
  rfl

theorem rename_inv_rename {Γ : Type} (a : finiteRenamingGroup) (Z : SampleDomain → Γ) : rename2 a⁻¹ (rename2 a Z) = Z := by
  rw [← rename_mul, inv_mul_cancel]
  rfl

end RealizedLineCompatibilityOfRenaming

open RealizedLineCompatibilityOfRenaming in
theorem realized_line_compatibility_of_renaming : RealizedLineCompatibilityOfRenaming := by
  intro hProdAux p _ _ W _ D S U lam m hU hUI hValid R h h' g v j hNz hvu hj hg0 hgh hRename
  have key := hProdAux controlled_limit_laws p W D S U lam m hU hUI hValid (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hNz hvu hj hg0 hgh (fun l hl => by rw [rename_mul, hRename l hl, rename_inv_rename])
  rw [← key, smul_smul, mul_inv_cancel_left]

end ZetaTheory.WittFrameConstruction.WittCoordinates2
