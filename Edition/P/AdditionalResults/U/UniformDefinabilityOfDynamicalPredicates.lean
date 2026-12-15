/- Reading edition
States that quantification over bounded-degree polynomials, closed sets and polynomial
self-maps is definable uniformly in parameters, and that presentation, correspondence,
block and support-point predicates are definable families.
-/

import P.AdditionalResults.U.UniformPreperiodicClosureBounds
set_option autoImplicit false
noncomputable section
namespace Complexes.ClosureComparison
open MvPolynomial Coordinates4 Bound2.A Complexes.FirstOrder3
def definableMapFamily (Γ : EncodedContext) {N d : Γ.α → ℕ} (f : ∀ a, ProjectiveEndomorphism ℂ (N a) (d a)) : Prop := bigN Γ N ∧ bigN Γ d ∧ IsDefinablePolynomialFamily (Γ.finiteIndex fun a => Fin (N a + 1)) fun z => (f z.1).F z.2
def BoundedQuantifierDefinability : Prop := GaloisBasis → ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ n, bigN Γ n →
  (∀ Φ : Γ.α → ℕ → Prop, (∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ m, bigN Δ m → IsFormula Δ fun b => Φ (σ b) (m b)) → IsFormula Γ fun a => ∃ m ≤ n a, Φ a m) ∧
  (∀ (κ : Γ.α → Type) [∀ a, NatCoded (κ a)] [∀ a, Fintype (κ a)] (Φ : ∀ a, (κ a → Place2 (ι a)) → Prop), IsPrimrecBoundedIndex Γ κ →
    (∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ P : ∀ b, κ (σ b) → Place2 (ι (σ b)), (IsDefinablePolynomialFamily (Δ.finiteIndex fun b => κ (σ b)) fun z => P z.1 z.2) → IsFormula Δ fun b => Φ (σ b) (P b)) →
      IsFormula Γ fun a => ∃ P : κ a → Place2 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P) ∧
  ∀ (U : ∀ a, Set (ι a → ℂ)) (Φ : ∀ a, Set (ι a → ℂ) → Prop), DefinableSetFamily Γ U → (∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ S : ∀ b, Set (ι (σ b) → ℂ), DefinableSetFamily Δ S → IsFormula Δ fun b => Φ (σ b) (S b)) →
    IsFormula Γ fun a => ∃ S, IsBoundedZeroLocus (n a) (U a) S ∧ Φ a S
def AlgebraicDefinabilityPackage : Prop := GaloisBasis → (∀ Γ n F, bigN Γ n → AdmissibleSubspaceSequence Γ F → IsFormula Γ fun a => IsAlgebraicBounded (n a) (F a)) ∧ (ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ n (P : ∀ a, Place2 (ι a)), bigN Γ n → IsDefinablePolynomialFamily Γ P →
    (IsFormula Γ fun a => P a = 0) ∧ (IsFormula Γ fun a => isBoundedPoly (n a) (P a)) ∧ IsFormula Γ fun a => (P a).IsHomogeneous (n a)) ∧
  (∀ Γ n N (Z : ∀ a, Set (CoordinateFamily (N a))), bigN Γ n → bigN Γ N → DefinableSetFamily Γ Z → (IsFormula Γ fun a => IsBoundedProjectiveVariety (n a) (Z a)) ∧ DefinableSetFamily Γ fun a => degreeClosure3 (n a) (Z a)) ∧
  ∀ k N (Y : Set (CoordinateFamily N)), N ≤ k → IsBoundedProjectiveVariety k Y → IsBoundedZeroLocus ((k + 2) ^ (k + 1)) {x | x ≠ 0} Y
def MapFamilyDefinability : Prop := GaloisBasis → ∀ (Γ : EncodedContext) (N d : Γ.α → ℕ), (∀ Φ : ∀ a, ProjectiveEndomorphism ℂ (N a) (d a) → Prop, bigN Γ N → bigN Γ d →
    (∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ f : ∀ b, ProjectiveEndomorphism ℂ (N (σ b)) (d (σ b)), definableMapFamily Δ f → IsFormula Δ fun b => Φ (σ b) (f b)) → IsFormula Γ fun a => ∃ f, Φ a f) ∧
  ∀ f : ∀ a, ProjectiveEndomorphism ℂ (N a) (d a), definableMapFamily Γ f → (∀ Δ σ, HomogeneousSelfMap Γ Δ σ → definableMapFamily Δ fun b => f (σ b)) ∧ ∀ n, bigN Γ n →
    (∀ x, Vec2 Γ x → Vec2 Γ fun a => (f a).map_mem2^[n a] (x a)) ∧ (DefinableSetFamily Γ fun a => preperiodicUpTo (f a) (n a)) ∧ (IsFormula Γ fun a => isBoundedMap (n a) (f a)) ∧ IsFormula Γ fun a => HasNullstellensatzCertificate (n a) (f a)
def PresentationPredicatesDefinable : Prop := GaloisBasis → (ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ n (U Z : ∀ a, Set (ι a → ℂ)), bigN Γ n → DefinableSetFamily Γ U → DefinableSetFamily Γ Z → (IsFormula Γ fun a => IsBoundedZeroLocus (n a) (U a) (Z a)) ∧ IsFormula Γ fun a => IsBoundedIrreducible (n a) (Z a)) ∧
  ∀ Γ n N M, bigN Γ n → bigN Γ N → bigN Γ M → (∀ Z : ∀ a, Set (CoordinateFamily (N a)), DefinableSetFamily Γ Z → IsFormula Γ fun a => JetCoordIdx (n a) (Z a)) ∧ (DefinableSetFamily Γ fun a => input_bound_double_exp ℂ (N a) (M a)) ∧
    ∀ Z : ∀ a, Set (PairedData (N a) (M a)), DefinableSetFamily Γ Z → IsFormula Γ fun a => IsBoundedBiconeVariety (n a) (Z a)
def ForAllAdmissibleData5 (Φ : ∀ (Γ : EncodedContext) {N d : Γ.α → ℕ}, (∀ a, ProjectiveEndomorphism ℂ (N a) (d a)) → (∀ a, Set (CoordinateFamily (N a))) → (Γ.α → ℕ) → Prop) : Prop :=
  GaloisBasis → ∀ (Γ : EncodedContext) (N d : Γ.α → ℕ) (f : ∀ a, ProjectiveEndomorphism ℂ (N a) (d a)) Z n, definableMapFamily Γ f → DefinableSetFamily Γ Z → bigN Γ n → Φ Γ f Z n
def CorrespondencePredicateDefinable : Prop := ForAllAdmissibleData5 fun Γ _ _ f Z n => IsFormula Γ fun a => hasScalingCorrespondence (n a) (f a) (Z a)
def BlockPredicatesDefinable : Prop := ForAllAdmissibleData5 fun Γ _ _ f Z n => (IsFormula Γ fun a => IsBoundedPreperiodicPiece (n a) (f a) (Z a)) ∧ IsFormula Γ fun a => IsLocallyBoundedCovered (n a) (f a) (Z a)
def SupportPointDefinable : Prop := GaloisBasis → ForBoundedPolynomialFamilies fun Γ ι _ _ => ∀ n Λ (y : ∀ a, ι a → ℂ), bigN Γ n → bigN Γ Λ → Vec2 Γ y → IsFormula Γ fun a => HasSmallMonomialRelation (n a) (Λ a) (y a)
def DefinabilityConsequences : Prop := GaloisBasis → PairRelationDefinable ∧ HullContainmentDefinable
end Complexes.ClosureComparison
