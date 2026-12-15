/- Reading edition
Defines proposition statements capturing monoid closure, prime-power congruence
invariance, integral transvection symmetry, Teichmüller diagonal symmetry, and
determinant-one frame transport reduction for label symmetries on Witt vector matrices.
-/

module

public import P.Zeta.F.FrameCombinationLawDefinitions
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.CoordinateModels (MatchedGenerated ControlledApprox mapFilt)

def LabelSymmetryOneAndMul : Prop := ForAdmissibleFrameCombinations fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  HasLabelSymmetry ξ (1 : Matrix B B (WittRing2 _)) ∧ ∀ g h : Matrix B B (WittRing2 _), HasLabelSymmetry ξ g → HasLabelSymmetry ξ h → HasLabelSymmetry ξ (g * h)

def LabelSymmetryModPowCongruence : Prop := ForAdmissibleFrameCombinations fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (WittRing2 p)), (∀ a b, (p : WittRing2 p) ^ n ∣ g a b - h a b) → HasLabelSymmetry ξ g → HasLabelSymmetry ξ h

def IntTransvectionLabelSymmetry : Prop := ForAdmissibleFrameCombinations fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → HasLabelSymmetry ξ (Matrix.transvection a b (c : WittRing2 p))

def TeichmullerDiagonalLabelSymmetry : Prop := ForAdmissibleFrameCombinations fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (PrimeCoordinates.PrimeFieldClosure p)ˣ), HasLabelSymmetry ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : PrimeCoordinates.PrimeFieldClosure p))))

def FrameTransportOfDetOneLabelSymmetry : Prop := DetOneFrameExtension → ForAdmissibleFrameCombinations fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (WittRing2 p)), g.det = 1 → HasLabelSymmetry ξ g) → frameTransport ξ

end ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors
