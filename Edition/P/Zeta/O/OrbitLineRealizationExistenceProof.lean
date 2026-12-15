/- Reading edition
Proves that if every torus orbit structure over odd primes admits orbit lines then every
admissible scheme admits an orbit line realization, by building one from scheme data.
-/

module

public import P.Zeta.O.OrbitLineAndTaggedTransportStatements
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open ZetaTheory.WittFrameConstruction AuxiliaryTheory AuxiliaryTheory.CoordinateModels

theorem exists_realization_of_orbit_lines : RealizationExistenceOfOrbitLines := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.exists_equivariant_realization hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.hScaledBound8; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end ZetaTheory.WittFrameConstruction.WittCoordinates2
