/- Reading edition
Combines an equivariant realization of an admissible scheme with the assumed existence of
orbit line data to construct the required frame data.
-/

import P.NumberFields.T.TaggedBasisAndOrbitLineTransportPart2

noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open ArithmeticCore.NumberFields AuxiliaryTheory AuxiliaryTheory.CoordinateModels

theorem realization_of_orbit_lines : OrbitLineRealizationExistence := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.exists_equivariant_realization hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.seven_le_prime; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates
