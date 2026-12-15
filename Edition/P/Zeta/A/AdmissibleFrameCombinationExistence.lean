/- Reading edition
Combines orbit line constructions, renaming compatibility and grading results to prove
that every admissible scheme carries a frame combination with compatible column gradings
and full combination laws.
-/

module

public import P.Zeta.G.GeometricLimitCompleteness
public import P.Zeta.T.TransvectionGenerationOfSpecialLinear
public import P.Zeta.P.PrimitiveMatrixCompletion
public import P.Zeta.T.TeichmullerWordCongruence
public import P.Zeta.W.WordCauchyEstimate
public import P.Zeta.O.OrbitPointsFromWordEstimates
public import P.Zeta.O.OrbitLinesFromOrbitPointsAssembly
public import P.Zeta.O.OrbitLineRenamingAssembly
public import P.Zeta.F.FrameGradingsAssembly
public import P.Zeta.F.FrameTransportAssembly
public import P.Zeta.F.FrameCombinationLawsAssembly

@[expose] public section

namespace ZetaTheory.WittFrameConstruction
open ZetaTheory.WittFrameConstruction ZetaTheory.WittFrameConstruction.WittCoordinates2

theorem exists_admissible_frame_combination : ForAdmissibleSchemes fun S U lam m => ∃ ξ, IsLawfulSchemeCombination S U lam m ξ := by
  intro p _ _ W _ D S U lam m hU hI ok
  have odd : p ≠ 2 := by have := S.hScaledBound8; omega
  have lines : ForOddPrimeTorusOrbits fun X => Nonempty (OrbitLines X) := fun p _ m Ω κ X h =>
    orbit_line_extension controlled_limit_laws witt_matrix_generation_mod_pow exists_det_one_frame_extension p m Ω κ X h
      (orbit_points_of_word_estimates controlled_limit_laws p m Ω κ X h (odd_prime_word_congruence_estimate p m Ω κ X h) (odd_prime_word_cauchy_estimate p m Ω κ X h))
  obtain ⟨ξ, hξ⟩ := scheme_combination_exists_of_orbit_lines controlled_limit_laws renaming_line_compatibility2 lines p W D S U lam m hU hI ok
  have ex := S.exact hU hI ok (m + 1)
  exact ⟨ξ, hξ, combination_laws_of_frame_transport controlled_limit_laws p _ _ _ ξ _ m.succ_pos odd ex hξ.1
    (frame_transport_of_symmetry witt_matrix_generation_mod_pow exists_det_one_frame_extension p _ _ _ ξ _ m.succ_pos odd ex hξ.1)⟩

end ZetaTheory.WittFrameConstruction
