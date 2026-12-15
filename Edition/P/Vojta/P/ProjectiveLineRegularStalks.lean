/- Reading edition
Transfers regularity from polynomial rings to the standard chart section rings and then to
every stalk of the projective line.
-/

module
public import P.Vojta.P.ProjectiveLineAbcReductionStatements
public import P.Vojta.P.ProjectiveLineStandardChartCover

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry

section

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

private theorem isRegularRing_of_chart_equiv (b : Fin 2)
    (e : Γ(projectiveLine, chartOpen b) ≃+* Polynomial ℚ) :
    IsRegularRing Γ(projectiveLine, (lineAffineChart b).1) :=
  IsRegularRing.of_ringEquiv e.symm

private theorem regular_stalk_of_regular_affine (U : projectiveLine.affineOpens)
    [IsRegularRing Γ(projectiveLine, U.1)] (y : projectiveLine) (hy : y ∈ U.1) :
    IsRegularLocalRing (projectiveLine.presheaf.stalk y) := by
  let p := (U.2.primeIdealOf ⟨y, hy⟩).asIdeal
  let := projectiveLine.presheaf.algebra_section_stalk (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (projectiveLine.presheaf.stalk (⟨y, hy⟩ : U.1))).toRingEquiv

theorem regular_stalks_of_chart_sections : RegularStalksOfChartSections := by
  intro h y
  obtain hy | hy := projective_line_charts_cover y
  · obtain ⟨e, -⟩ := h 0
    have := isRegularRing_of_chart_equiv 0 e
    exact regular_stalk_of_regular_affine (lineAffineChart 0) y hy
  · obtain ⟨e, -⟩ := h 1
    have := isRegularRing_of_chart_equiv 1 e
    exact regular_stalk_of_regular_affine (lineAffineChart 1) y hy

end

end ArithmeticCore.V.SchemeSetting2
