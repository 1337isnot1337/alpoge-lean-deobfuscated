/- Reading edition
Combines rational point estimates with assumed structural inputs to derive volume facts,
extracting a transcendence-type datum and generators from the hypotheses for each
dimension.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialSectionBoundsAndSeparation

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

theorem volume_facts_from_rational_estimates : VolumeFactsFromRationalEstimates := by
  intro hGridEval hPL hSP n X O
  obtain ⟨⟨s, hs⟩, hP⟩ := hGridEval n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, -⟩ := hP s hs
  let C : CombinedExplicitBoundsForm.DifferentialFieldPresentation d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hC : C.τ = X.τ := hyT
  obtain ⟨hq, hl⟩ := hPL d C O
  rw [hC] at hq hl
  exact ⟨hq, hl, fun π hπ hDivEq2 hlt => hSP d C O π hDivEq2 hπ hlt⟩

end ArithmeticCore.MilnorWood2.Cone
