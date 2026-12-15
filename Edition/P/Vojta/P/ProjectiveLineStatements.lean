/- Reading edition
Defines the rational projective line as Proj of a two-variable polynomial ring with charts
and affine coordinate, and packages integrality, properness, smoothness, chart and
regularity facts into one implication.
-/

module
public import P.Vojta.A.ArithmeticHeightReductionStatements

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open AlgebraicGeometry CategoryTheory MvPolynomial SmoothProjModel

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev gradedPieces : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev projectiveLine : Scheme := Proj gradedPieces

theorem X_mem_degree_one (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ gradedPieces 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev chartOpen (i : Fin 2) : projectiveLine.Opens :=
  Proj.basicOpen gradedPieces (X i)

noncomputable def structureMorphism : projectiveLine ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero gradedPieces ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (gradedPieces 0)))

@[instance_reducible]
noncomputable def functionFieldAlgebra2 [IsIntegral projectiveLine] :
    Algebra ℚ projectiveLine.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ structureMorphism.appTop ≫
    projectiveLine.presheaf.germ ⊤ (genericPoint projectiveLine) trivial).hom

noncomputable def affineCoordinate [IsIntegral projectiveLine] [Nonempty (chartOpen 0)] :
    projectiveLine.functionField :=
  projectiveLine.germToFunctionField (chartOpen 0)
    ((Proj.basicOpenIsoAway gradedPieces (X 0) (X_mem_degree_one 0) one_pos).hom
      (HomogeneousLocalization.Away.mk gradedPieces (X_mem_degree_one 0) 1 (X 1) (by
        simpa using X_mem_degree_one 1)))

def lineIsIntegral : Prop := IsIntegral projectiveLine

def lineIsProper : Prop := IsProper structureMorphism

def lineIsSmooth : Prop := SmoothOfRelativeDimension 1 structureMorphism

def chartsNonempty : Prop := ∀ i, Nonempty (chartOpen i)

def chartsCover : Prop := ∀ x : projectiveLine, x ∈ chartOpen 0 ∨ x ∈ chartOpen 1

def affineCoordNonzero : Prop :=
  ∀ [IsIntegral projectiveLine] [Nonempty (chartOpen 0)], affineCoordinate ≠ 0

def affineCoordRegularIff : Prop :=
  ∀ [IsIntegral projectiveLine] [Nonempty (chartOpen 0)] (x : projectiveLine),
    (x ∈ chartOpen 0 ↔ IsRegularAt2 x affineCoordinate) ∧
      (x ∈ chartOpen 1 ↔ IsRegularAt2 x affineCoordinate⁻¹)

def chartRegularFunctions : Prop :=
  ∀ [IsIntegral projectiveLine] [Nonempty (chartOpen 0)] (y : projectiveLine.functionField),
    ((∀ x ∈ chartOpen 0, IsRegularAt2 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ functionFieldAlgebra2 {affineCoordinate}) ∧
    ((∀ x ∈ chartOpen 1, IsRegularAt2 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ functionFieldAlgebra2 {affineCoordinate⁻¹})

def affineCoordDifferentialNonzero : Prop :=
  ∀ [IsIntegral projectiveLine] [Nonempty (chartOpen 0)],
    @KaehlerDifferential.D ℚ projectiveLine.functionField _ _ functionFieldAlgebra2 affineCoordinate ≠ 0

def existsRationalPoint : Prop :=
  ∃ (pt : projectiveLine) (iso : projectiveLine.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((projectiveLine.residue pt).hom (projectiveLine.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ structureMorphism.appTop).hom c))) = c

def projectiveLineModelStatement : Prop :=
  lineIsIntegral → lineIsProper → lineIsSmooth → chartsNonempty → chartsCover →
    affineCoordNonzero → affineCoordRegularIff → chartRegularFunctions → affineCoordDifferentialNonzero →
    existsRationalPoint → LogFormCurveExample

end ArithmeticCore.V.SchemeSetting2
