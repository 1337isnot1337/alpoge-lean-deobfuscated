/- Reading edition
Proves `eq_of_controlled_approx_zero`, of type `ControlledApproxZeroEq`. Inputs: `L`, `x`, `y`,
and `h = ⟨hxy, hyx⟩`, the two-sided zero bound from the imported statement. Proof: `ext a`; `hxy
a` and `hyx a`, after `sub_zero`, give the two inequalities between `x a` and `y a`;
`le_antisymm` closes the goal.
-/

module

public import P.Zeta.O.OrbitLineLemmaStatements
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

theorem eq_of_controlled_approx_zero : ControlledApproxZeroEq := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
