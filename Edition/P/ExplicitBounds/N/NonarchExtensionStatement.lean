/- Reading edition
Defines the statement that any nonarchimedean absolute value on a number field
extends to an algebraically closed characteristic zero field. It also defines an
implication from four assumed statements and that extension statement to a local
tangent bound, and applies that assumed implication. The name
`ResidueRatioPlaceStatement` is that implication, with no residue ratio stated here.
-/

import P.ExplicitBounds.C.ConjugateTangentStatements

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.LevelPolynomials
open Polynomial NumberField ProjectiveEstimates.LevelBounds

def NonarchExtensionExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : AbsoluteValue F ℝ),
  IsNonarchimedean w → ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (ι : F →+* L)
    (w' : AbsoluteValue L ℝ), IsNonarchimedean w' ∧ ∀ z, w' (ι z) = w z

def ResidueRatioPlaceStatement : Prop :=
  rootInvariantsSpec → conjugateRootExpansion → rootLogDerivBound → rootLogDerivIntegral → NonarchExtensionExists → localTangentBound

theorem localLogFactorBound_of (hE : NonarchExtensionExists) (hB : ResidueRatioPlaceStatement) : CombinedRootVariationReduction :=
  fun h₁ h₂ h₃ h₄ => hB h₁ h₂ h₃ h₄ hE

end ArithBounds.ProjectiveEstimates.LevelPolynomials
