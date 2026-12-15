/- Reading edition
Defines the chart, boundary, specialization, height and field extension statements used to
reduce uniform number field abc to a scheme height inequality.
-/

module
public import P.Vojta.P.ProjectiveLineThreePointModel
public import P.Vojta.S.SchemeTopFormHeightInequality
public import P.AdditionalResults.U.UniformNumberFieldAbcStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry NumberField Module SmoothProjModel

section

attribute [-instance] SmoothProjModel.instCharZeroFunctionField

def UniformAbcOfSchemeHeight : Prop := SchemeTopFormHeightBound → StatementData.UniformNumberFieldAbc

def ChartSectionsPolynomial : Prop :=
  ∀ b : Fin 2, ∃ e : Γ(projectiveLine, chartOpen b) ≃+* Polynomial ℚ,
    ∀ (x : projectiveLine) (hx : x ∈ chartOpen b),
      algebraMap _ projectiveLine.functionField
          (projectiveLine.presheaf.germ (chartOpen b) x hx (e.symm Polynomial.X)) =
        lineCoordinates (b + 1) / lineCoordinates b

def ProjectiveLineRegularStalks : Prop :=
  ∀ y : projectiveLine, IsRegularLocalRing (projectiveLine.presheaf.stalk y)

def RegularStalksOfChartSections : Prop := ChartSectionsPolynomial → ProjectiveLineRegularStalks

def BoundaryRadicalInCharts : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(projectiveLine, chartOpen b),
    (lineAffineChart b).2.fromSpec ⁻¹' (exists_canonical_ncd_ample_weil : Set projectiveLine) =
        PrimeSpectrum.zeroLocus {h} ∧
      (Ideal.span {h}).IsRadical ∧
      ∀ (x : projectiveLine) (hx : x ∈ chartOpen b),
        algebraMap _ projectiveLine.functionField
            (projectiveLine.presheaf.germ (chartOpen b) x hx h) =
          boundaryFn b

def BoundaryRadicalOfChartSections : Prop := ChartSectionsPolynomial → BoundaryRadicalInCharts

def BoundaryIdealChartEquations : Prop :=
  ∀ b : Fin 2, ∃ h : Γ(projectiveLine, chartOpen b),
    boundaryIdeal.ideal (lineAffineChart b) = Ideal.span {h} ∧
      ∀ (x : projectiveLine) (hx : x ∈ chartOpen b),
        algebraMap _ projectiveLine.functionField
            (projectiveLine.presheaf.germ (chartOpen b) x hx h) =
          boundaryFn b

def BoundaryEquationsOfRadical : Prop := BoundaryRadicalInCharts → BoundaryIdealChartEquations

def BoundaryLocalParameters : Prop :=
  ∀ y : projectiveLine, ∃ (U : projectiveLine.affineOpens) (hy : y ∈ U.1) (n : ℕ)
    (f : Fin n → Γ(projectiveLine, U.1)) (J : Finset (Fin n)),
    isRegularSystemOfParameters (projectiveLine.presheaf.stalk y) n
        (fun i => projectiveLine.presheaf.germ U.1 y hy (f i)) ∧
      boundaryIdeal.ideal U = Ideal.span {∏ i ∈ J, f i}

def BoundaryParametersOfChartEquations : Prop :=
  ChartSectionsPolynomial → BoundaryIdealChartEquations → BoundaryLocalParameters

def LineLogFormsOfBoundaryEquations : Prop :=
  BoundaryIdealChartEquations →
    ∀ i, projectiveLineModel.IsSaturatedForm boundaryIdeal 0 (lineForms i)

def BoundaryPolynomialStalkVanishing : Prop :=
  projectiveLineModel.HomogeneousLocallyVanishing boundaryIdeal boundaryPoly

def StalkVanishingOfBoundaryEquations : Prop :=
  BoundaryIdealChartEquations → BoundaryPolynomialStalkVanishing

def TruncatedCountLeRadical : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [Algebra ℚ F] (x : F), x ≠ 0 → x ≠ 1 →
    projectiveLineModel.truncatedCount2 boundaryIdeal ![1, x] ≤ StatementData.logarithmicRadical2 x

def CountBoundOfStalkVanishing : Prop := BoundaryPolynomialStalkVanishing → TruncatedCountLeRadical

def AffinePointOverSimpleExtension : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    ∃ (P : projectiveLineModel.RationalPoint2 (IntermediateField.adjoin ℚ {x}))
      (s : projectiveLineModel.X.presheaf.stalk P.pt),
      algebraMap _ projectiveLineModel.K s = lineParameter ∧
        P.iso ((projectiveLineModel.X.residue P.pt).hom s) =
          ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩

def AffinePointOfChartSections : Prop := ChartSectionsPolynomial → AffinePointOverSimpleExtension

def LineCoordinatesAndFormsEvaluation : Prop :=
  ∀ (F : Type) [Field F] [Algebra ℚ F] (P : projectiveLineModel.RationalPoint2 F)
    (s : projectiveLineModel.X.presheaf.stalk P.pt) (x : F),
    algebraMap _ projectiveLineModel.K s = lineParameter →
    P.iso ((projectiveLineModel.X.residue P.pt).hom s) = x →
    IsProjectiveReduction P projectiveLineModel.coord ![1, x] ∧ IsProjectiveReduction P lineForms ![1, x]

def AvoidBoundaryOfChartEquations : Prop :=
  BoundaryIdealChartEquations →
    ∀ (F : Type) [Field F] [Algebra ℚ F] (P : projectiveLineModel.RationalPoint2 F)
      (s : projectiveLineModel.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ projectiveLineModel.K s = lineParameter →
      P.iso ((projectiveLineModel.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ boundaryIdeal.support

def ClosedSubsetPolynomialVanishing : Prop :=
  ∀ Z : TopologicalSpace.Closeds projectiveLineModel.X, Z ≠ ⊤ →
    ∃ f : Polynomial ℚ, f.Monic ∧
      ∀ (F : Type) [Field F] [Algebra ℚ F] (P : projectiveLineModel.RationalPoint2 F)
        (s : projectiveLineModel.X.presheaf.stalk P.pt),
        algebraMap _ projectiveLineModel.K s = lineParameter → P.pt ∈ Z →
        Polynomial.aeval (P.iso ((projectiveLineModel.X.residue P.pt).hom s)) f = 0

def ClosedSubsetPolyOfChartSections : Prop := ChartSectionsPolynomial → ClosedSubsetPolynomialVanishing

def LogHeightOnePairEqAffine : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F),
    Height.logHeight ![1, x] = Height.logHeight₁ x

def RadicalDiscriminantExtensionBound : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] (x : L),
    x ≠ 0 → x ≠ 1 →
    StatementData.logarithmicRadical2 x + Real.log |(discr L : ℝ)| / finrank ℚ L ≤
      StatementData.logarithmicRadical2 (algebraMap L F x) + Real.log |(discr F : ℝ)| / finrank ℚ F

end

end ArithmeticCore.V.SchemeSetting2
