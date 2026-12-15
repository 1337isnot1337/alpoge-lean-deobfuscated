/- Reading edition
Formulates uniform bounds over number fields of bounded degree, covering isogeny classes,
quasi-inverse degrees, torsion-to-isogeny lifting, period lattices, finitely many CM
structures, and elliptic Galois images of bounded index.
-/

import P.AdditionalResults.A.AbelianVarietyUniformBoundStatements

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open NumberFieldHeights4 CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open scoped MatrixGroups
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {K : Ground2} (X : ℕ) (A B : AbelianVariety2 K)

def FinitelyManyIsogenyClasses : Prop := ∃ l : List (AbelianVariety2 K), l.length ≤ X ∧ ∀ B : AbelianVariety2 K, B.dim2 = A.dim2 →
  (∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic2) f).Finite) → ∃ C ∈ l, Nonempty (B.toGrp ≅ C.toGrp)

def IsogenyHasBoundedInverse : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ f : A.toGrp ⟶ B.toGrp, kernel (algebraMap K Algebraic2) f ⊆ {1} →
  ∃ f' : B.toGrp ⟶ A.toGrp, (f ≫ f').hom.hom = 𝟙 A.X ^ N

def ExistsIsogenyOfLargeLevel : Prop := ∀ n, X < n → ∀ φ : GeometricPoint2 A → GeometricPoint2 B, MulOnTorsion n φ →
  (∀ s P, P ^ n = 1 → φ (act2 s P) = act2 s (φ P)) → (∀ P, P ^ n = 1 → φ P = 1 → P = 1) →
    ∃ f : A.toGrp ⟶ B.toGrp, (kernel (algebraMap K Algebraic2) f).Finite

section
variable {A} {σ : K →+* ℂ} (u : (Fin A.dim2 → ℂ) →+ Additive (A.RationalPoint2 σ))
def IsAnalyticUniformization2 : Prop := ∃ (U : _) (t : Fin A.dim2 → Γ(A.X.left, U)), Function.Surjective u ∧
  (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => value2 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
  ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value2 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

theorem periodLatticeRealization_iff (Λ) : A.PeriodLatticeRealization2 σ Λ ↔
    ∃ u : _ →+ Additive (A.RationalPoint2 σ), u.ker = Λ ∧ IsAnalyticUniformization2 u :=
  ⟨fun ⟨u, U, t, a, b⟩ => ⟨u, a, U, t, b⟩, fun ⟨u, a, U, t, b⟩ => ⟨u, U, t, a, b⟩⟩

def ImportedOverGround {I : Type} [Fintype I] (P : Matrix (Fin A.dim2) I ℂ) (E : Matrix I I ℤ) : Prop :=
  ∀ τ : ℂ ≃+* ℂ, (∀ x, τ (σ x) = σ x) → ∀ n : ℕ, n ≠ 0 → ∀ m q : Fin 2 → I → ℤ,
    (∀ k, (u (P *ᵥ fun i => q k i / n)).toMul.left = specMap2 (τ : ℂ →+* ℂ) ≫ (u (P *ᵥ fun i => m k i / n)).toMul.left) →
      τ (Complex.exp (2 * Real.pi * Complex.I * ((m 0 ⬝ᵥ E *ᵥ m 1 : ℤ) / n))) =
        Complex.exp (2 * Real.pi * Complex.I * ((q 0 ⬝ᵥ E *ᵥ q 1 : ℤ) / n))
end

def BoundedPeriodPolarization : Prop := ∀ σ (u : _ →+ Additive (A.RationalPoint2 σ)), IsAnalyticUniformization2 u →
  ∃ (P : _) (j : BlockSquareMatrix A.dim2 ℝ) (E : _), IsLatticePeriodMatrix u.ker P j ∧ IsPositiveAlternatingForm j E ∧ E.det ≤ X ∧ ImportedOverGround u P E

def IsogenyBoundsStatement : Prop := ∀ g d (K : Ground2) [NumberField K] (A B : AbelianVariety2 K), finrank ℚ K ≤ d → A.dim2 ≤ g →
  B.dim2 ≤ g → FinitelyManyIsogenyClasses (bound g d) A ∧ IsogenyHasBoundedInverse (bound g d) A B ∧ ExistsIsogenyOfLargeLevel (bound g d) A B ∧
    BoundedPeriodPolarization (bound g d) A

def FinitelyManyCMComplexStructures : Prop := ∀ g d, ∃ S : Finset (BlockSquareMatrix g ℝ), S.card ≤ bound g d ∧
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K), finrank ℚ K ≤ d → A.dim2 = g → ∀ σ Λ P (j : BlockSquareMatrix g ℝ),
    A.PeriodLatticeRealization2 σ Λ → IsLatticePeriodMatrix Λ P j → IsLieAbelian (lieHullOfMatrix j) → ∃ P', ∃ j' ∈ S, IsLatticePeriodMatrix Λ P' j'

variable {A} in
def ActsByMatrixOnTorsion {n : ℕ} (e : Multiplicative (Fin 2 → ZMod n) →* GeometricPoint2 A) (s : Algebraic2 ≃ₐ[K] Algebraic2)
    (a : Matrix (Fin 2) (Fin 2) (ZMod n)) : Prop := ∀ v, act2 s (e (ofAdd v)) = e (ofAdd (a *ᵥ v))

def BoundedIndexEllipticImage : Prop := ∃ M, 0 < M ∧ M ≤ X ∧ ∀ n ≠ 0, ∀ e : Multiplicative (Fin 2 → ZMod n) →* GeometricPoint2 A, Function.Injective e →
  (∀ a : SL(2, ZMod n), (∃ Y : Matrix (Fin 2) (Fin 2) (ZMod n), a.1 = 1 + M • Y) → ∃ s ∈ commutator _, ActsByMatrixOnTorsion e s a.1) ∧
    Nat.card (GL (Fin 2) (ZMod n)) ≤ X * Nat.card {a : GL (Fin 2) (ZMod n) | ∃ s, ActsByMatrixOnTorsion e s a.1}

def DimensionOneBound : Prop := ∀ d (K : Ground2) [NumberField K] (A : AbelianVariety2 K), finrank ℚ K ≤ d → A.dim2 = 1 →
  IsEndomorphismRing (baseChangedGroupObject A) ℤ → BoundedIndexEllipticImage (bound 1 d) A

end TorsionPoints2
