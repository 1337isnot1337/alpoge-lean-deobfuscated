/- Reading edition
Derives a graded finiteness statement by showing each graded piece of the complex is a
finitely generated module over the base ring, using an assumed componentwise hypothesis.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

universe u

theorem graded_piece_finite_reduction : ProjectiveFromFreePieces.{u} := by
  intro hFinite ι B _ _ _ C d _
  have : Module.Finite B (C.gradedPiece 0 d) := (hFinite ι B C 0 d).2
  have : Module.FinitePresentation B (C.blockOfSubmodules d) := Module.finitePresentation_of_finite _ _
  exact ⟨Module.Flat.projective_of_finitePresentation, inferInstance⟩

end ArithmeticCore.AbelianHeights2.AlgebraicTools
