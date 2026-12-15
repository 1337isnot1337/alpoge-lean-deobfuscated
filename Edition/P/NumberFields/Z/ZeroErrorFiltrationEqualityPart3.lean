/- Reading edition
Proves that controlled approximation with zero error forces equality of filtrations by
applying antisymmetry to their steps at every real index.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart3

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

theorem zero_distance_eq : ZeroDistanceEq := by
  intro L _ x y h
  obtain ⟨hxy, hyx⟩ := h
  ext a
  have h₁ := hxy a
  have h₂ := hyx a
  rw [sub_zero] at h₁ h₂
  exact le_antisymm h₁ h₂

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
