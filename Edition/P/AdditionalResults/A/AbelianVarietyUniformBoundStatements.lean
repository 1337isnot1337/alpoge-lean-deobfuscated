/- Reading edition
Formulates uniform statements for abelian varieties over number fields, covering
endomorphism rings, kernel sizes, Galois-equivariant lifting of torsion maps, stable
subgroups, torsion counts and period lattice finiteness.
-/

import P.AdditionalResults.L.LatticeOrdersAndComplexStructures
import P.AdditionalResults.A.AbelianVarietyArithmeticAndEnumeration

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj NumberField Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

abbrev BlockSquareMatrix (g : ℕ) (R : Type) := Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R

section
variable {F : Type} [Field F] (i : F →+* Algebraic2) (G H : Grp (Over (Spec (.of F))))

def IsEndomorphismRing (R : Type) [Ring R] : Prop := ∃ φ : R ≃ (G ⟶ G), ∀ a b,
  φ (a * b) = φ b ≫ φ a ∧ (φ (a + b)).hom.hom = (φ a).hom.hom * (φ b).hom.hom

variable {G H} in
def kernel (f : G ⟶ H) : Set (Over.mk (specMap2 i) ⟶ G.X) := {P | P ≫ f.hom.hom = 1}

def SmallKernelIsogenyExists (X : ℕ) : Prop := (∃ f : G ⟶ H, (kernel i f).Finite) → ∃ f : G ⟶ H, (kernel i f).encard ≤ X
end

variable {K : Ground2} (X : ℕ) (A B : AbelianVariety2 K)

abbrev baseChangedGroupObject : Grp (Over (Spec (.of Algebraic2))) := (Over.pullback (specMap2 (algebraMap K Algebraic2))).mapGrp.obj A.toGrp

abbrev GeometricPoint2 : Type := A.RationalPoint2 (algebraMap K Algebraic2)

variable {A} in
def act2 (s : Algebraic2 ≃ₐ[K] Algebraic2) (P : GeometricPoint2 A) : GeometricPoint2 A :=
  (Over.homMk (specMap2 (s : Algebraic2 →+* Algebraic2)) (by
    simp only [Over.mk_hom, specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext s.commutes)) :
    Over.mk (specMap2 (algebraMap K Algebraic2)) ⟶ Over.mk (specMap2 (algebraMap K Algebraic2))) ≫ P

variable {A B} in
def MulOnTorsion (n : ℕ) (φ : GeometricPoint2 A → GeometricPoint2 B) : Prop := ∀ P Q, P ^ n = 1 → Q ^ n = 1 → φ (P * Q) = φ P * φ Q

def IsCM2 (x : Algebraic2) : Prop := ∃ y, ∀ e : Algebraic2 →+* ℂ, e y = starRingEnd ℂ (e x)

def KernelCardBounds : Prop := SmallKernelIsogenyExists (algebraMap K Algebraic2) A.toGrp B.toGrp X ∧ SmallKernelIsogenyExists (RingHom.id _) (baseChangedGroupObject A) (baseChangedGroupObject B) X

def GaloisMapsLiftToHom : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ n ≠ 0, ∀ φ : GeometricPoint2 A → GeometricPoint2 B, MulOnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (act2 s P) = act2 s (φ P)) →
    ∃ f : A.toGrp ⟶ B.toGrp, ∀ P : GeometricPoint2 A, P ^ n = 1 → P ≫ f.hom.hom = φ P ^ N

def StableSubgroupProjector : Prop := ∀ n ≠ 0, ∀ H : Subgroup (GeometricPoint2 A), (∀ P ∈ H, P ^ n = 1 ∧ ∀ s, act2 s P ∈ H) →
  ∃ (N : ℕ) (u : A.toGrp ⟶ A.toGrp), 0 < N ∧ N ≤ X ∧ (∀ P : GeometricPoint2 A, P ^ n = 1 → P ≫ u.hom.hom ∈ H) ∧
    (∀ P ∈ H, ∃ Q : GeometricPoint2 A, Q ^ n = 1 ∧ Q ≫ u.hom.hom = P ^ N) ∧ (n.Prime → X < n → ∀ P ∈ H, P ≫ u.hom.hom = P)

def GaloisSpansEndomorphisms : Prop := ∀ n ≠ 0, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : GeometricPoint2 A → GeometricPoint2 A, MulOnTorsion n φ →
  (∀ (u : A.toGrp ⟶ A.toGrp) (P : GeometricPoint2 A), P ^ n = 1 → φ (P ≫ u.hom.hom) = φ P ≫ u.hom.hom) →
    ∃ l : List (Algebraic2 ≃ₐ[K] Algebraic2), ∀ P, P ^ n = 1 → φ P ^ N = (l.map (act2 · P)).prod

def importedTorsionCM : Prop :=
  {P : GeometricPoint2 A | IsOfFinOrder P ∧ ∀ s, (∀ x, IsCM2 x → s x = x) → act2 s P = P}.encard ≤ X ∧
    {P : A.RationalPoint2 (RingHom.id K) | IsOfFinOrder P}.encard ≤ X

def LadicPrimeBound : Prop := A.dim2 ≠ 0 → ∀ l : ℕ, l.Prime →
  (∀ s : Algebraic2 ≃ₐ[K] Algebraic2, (∀ ζ, IsOfFinOrder ζ → s ζ = ζ) →
    ∃ k, ∀ P : GeometricPoint2 A, P ^ l = 1 → act2 (s ^ l ^ k) P = P) → l ≤ X

def EndomorphismOrderFiniteness : Prop := ∀ g d, ∃ S : Finset (Subring (BlockSquareMatrix g ℤ)), S.card ≤ bound g d ∧ (∀ R ∈ S, Order (bound g d) R) ∧
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), finrank ℚ K ≤ d → A.dim2 = g →
    (∃ R ∈ S, IsEndomorphismRing (baseChangedGroupObject A) R) ∧ ∃ R ∈ S, IsEndomorphismRing A.toGrp R

def PeriodLatticeFiniteness : Prop := ∀ g d, ∃ S : Finset (LieSubalgebra ℚ (BlockSquareMatrix g ℚ) × BlockSquareMatrix g ℤ), S.card ≤ bound g d ∧
  (∀ x ∈ S, BoundedLieData (bound g d) x) ∧
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), finrank ℚ K ≤ d → A.dim2 = g → ∀ σ,
    (∃ Λ, A.PeriodLatticeRealization2 σ Λ) ∧ ∀ Λ, A.PeriodLatticeRealization2 σ Λ → ∃ P j E, IsLatticePeriodMatrix Λ P j ∧ IsPositiveAlternatingForm j E ∧ (lieHullOfMatrix j, E) ∈ S

def importedTwoVarietyStatement : Prop := ∀ g d (K : Ground2) [NumberField K] (A B : AbelianVariety2 K), finrank ℚ K ≤ d → A.dim2 ≤ g →
  B.dim2 ≤ g → KernelCardBounds (bound g d) A B ∧ GaloisMapsLiftToHom (bound g d) A B ∧ StableSubgroupProjector (bound g d) A ∧ GaloisSpansEndomorphisms (bound g d) A ∧
    importedTorsionCM (bound g d) A ∧ LadicPrimeBound (bound g d) A

def CMFieldProperties2 : Prop := (∀ ζ, IsOfFinOrder ζ → IsCM2 ζ) ∧ ∀ (F : Ground2) [NumberField F],
  IsTotallyReal F ∨ IsCMField F → ∀ x ∈ F, IsCM2 x

end TorsionPoints2
