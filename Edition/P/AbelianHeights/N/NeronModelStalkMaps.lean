/- Reading edition
Defines the generic point of a smooth model, maps from its stalks into the function field
and from the base ring, and states injectivity, fraction representation, formal smoothness
and base compatibility.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : AbelianVariety2 L} (𝒩 : ImportedSmoothModel A R)

def genericPointImage : 𝒩.left := 𝒩.generic2 (genericPoint A.toOver.left)

def stalkToFunctionField {z : 𝒩.left} (h : genericPointImage 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.generic2.stalkMap (genericPoint A.toOver.left)

def baseToStalk3 (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev stalkAlgebra4 (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (baseToStalk3 𝒩 z).hom.toAlgebra

def StalkMapInjective : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety2 L) (𝒩 : ImportedSmoothModel A R) (z : 𝒩.left) (h : genericPointImage 𝒩 ⤳ z),
      Function.Injective (stalkToFunctionField 𝒩 h).hom

def FunctionFieldFractionsOfStalk : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : AbelianVariety2 L) (𝒩 : ImportedSmoothModel A R) (z : 𝒩.left) (h : genericPointImage 𝒩 ⤳ z)
    (x : A.functionField2), ∃ a b : 𝒩.left.presheaf.stalk z,
      (stalkToFunctionField 𝒩 h).hom b ≠ 0 ∧ x * (stalkToFunctionField 𝒩 h).hom b = (stalkToFunctionField 𝒩 h).hom a

def StalksFormallySmooth : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety2 L) (𝒩 : ImportedSmoothModel A R)
    (z : 𝒩.left), letI := stalkAlgebra4 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def StalkMapCompatible : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : AbelianVariety2 L) (𝒩 : ImportedSmoothModel A R)
    (z : 𝒩.left) (h : genericPointImage 𝒩 ⤳ z) (r : R),
      (stalkToFunctionField 𝒩 h).hom ((baseToStalk3 𝒩 z).hom r) = algebraMap L A.functionField2 (algebraMap R L r)

end ArithmeticCore.AbelianHeights2.Neron2.localRingsAreSmooth
