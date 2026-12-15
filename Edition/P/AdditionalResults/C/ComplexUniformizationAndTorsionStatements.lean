/- Reading edition
Formulates the existence of common exponential coordinates, discreteness and full real
span of exponential kernels, and the expected torsion cardinality over algebraically
closed fields.
-/

import P.AdditionalResults.N.NormalizedComplexExponentialMap

namespace Hypotheses

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain AbelianVarietyArithmetic
variable {K F : ComplexSubfield}

structure GaussianRayAgreement (X : AbelianVariety3 K) where
  U : X.X.left.Opens
  t : Fin (dim X) → Γ(X.X.left, U)
  exp : ∀ σ : K →+* ℂ, ∃ u : (Fin (dim X) → ℂ) →+ CoordinateFamily X σ, IsNormalizedExponential t u

def HasUniformizationCoordinates : Prop := ∀ (K : ComplexSubfield) (X : AbelianVariety3 K), Nonempty (GaussianRayAgreement X)

def ExponentialKernelIsLattice : Prop :=
  ∀ (K : ComplexSubfield) (X : AbelianVariety3 K) (U : X.X.left.Opens) (t : Fin (dim X) → Γ(X.X.left, U))
    (σ : K →+* ℂ) (u : (Fin (dim X) → ℂ) →+ CoordinateFamily X σ), IsNormalizedExponential t u →
    DiscreteTopology u.ker ∧ Submodule.span ℝ (u.ker : Set (Fin (dim X) → ℂ)) = ⊤

def AlgebraicallyClosedTorsionCard : Prop :=
  ∀ (K : ComplexSubfield) (X : AbelianVariety3 K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (i : K →+* Ω) (n : ℕ), n ≠ 0 →
    Nat.card (nsmulAddMonoidHom (α := CoordinateFamily X i) n).ker = n ^ (2 * dim X)

end Hypotheses
