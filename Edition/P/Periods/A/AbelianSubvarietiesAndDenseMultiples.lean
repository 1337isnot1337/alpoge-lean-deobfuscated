/- Reading edition
Defines geometric embeddings, avoidance of lower-dimensional images by nonzero multiples,
simplicity, and hypotheses relating these conditions to density and theta uniformization.
-/

import P.Periods.T.ThetaUniformizationHeightCriteria

namespace PeriodLatticeRealization

open AbelianVarietyGalois CategoryTheory

variable {K : ComplexSubfield} {A B : AbelianVariety3 K}

def IsGeometricEmbedding (φ : GeometricPoint2 B →+ GeometricPoint2 A) : Prop :=
  Function.Injective φ ∧ ∃ f : B.X ⟶ A.X, ∀ Q, (φ Q).hom = Q.hom ≫ f

def AvoidsProperSubvarietyMultiples (P : CoordinateFamily A (RingHom.id K)) : Prop := ∀ (B : AbelianVariety3 K) (φ : GeometricPoint2 B →+ GeometricPoint2 A) (n : ℕ),
  IsGeometricEmbedding φ → dim B < dim A → n ≠ 0 → CoordinateFamily.map A (algebraMap K AlgNumbers) rfl (n • P) ∉ φ.range

def IsSimpleAbelianVariety (A : AbelianVariety3 K) : Prop := ∀ (B : AbelianVariety3 K) (φ : GeometricPoint2 B →+ GeometricPoint2 A), IsGeometricEmbedding φ → dim B < dim A → dim B = 0

def DenseMultiplesCriterion : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (P : CoordinateFamily A (RingHom.id K)),
  (AvoidsProperSubvarietyMultiples P → HasDenseMultiples P) ∧ (IsSimpleAbelianVariety A → ¬ IsOfFinAddOrder P → AvoidsProperSubvarietyMultiples P)

def ThetaUniformizationExistence2 : Prop := (∀ g ≠ 0, ∃ N, AdmissibleUniformizationLevel g N) ∧ ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K)
  (e : AlgNumbers →+* ℂ), ∃ k, ∀ N ≠ 0, 16 ∣ N → ∃ m, Nonempty (ThetaUniformization3 A (e.comp (algebraMap K AlgNumbers)) (dim A) k N m)

end PeriodLatticeRealization
