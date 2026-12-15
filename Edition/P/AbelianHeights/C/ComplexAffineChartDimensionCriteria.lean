/- Reading edition
States domain and transcendence degree conditions for complexified affine charts and a
local coordinate criterion requiring an invertible strict derivative along the
uniformization.
-/

module
public import P.AbelianHeights.A.AnalyticSectionIndependence

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct

namespace AbelianVariety2

variable {F : Type} [Field F]

@[instance_reducible] def sectionAlgebra (A : AbelianVariety2 F) (W : A.toOver.left.Opens) :
    Algebra F Γ(A.toOver.left, W) :=
  ((Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫
    A.toOver.left.presheaf.map (homOfLE le_top).op).hom.toAlgebra

end AbelianVariety2

def complexAffineSectionsDomain : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sectionAlgebra W
      IsDomain (ℂ ⊗[F] Γ(A.toOver.left, W))

def functionFieldTrdegBound : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F), Algebra.trdeg F A.functionField2 ≤ A.dim

def complexAffineSectionsTrdegBound : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (W : A.toOver.left.Opens),
    Nonempty W → IsAffineOpen W →
      letI := σ.toAlgebra
      letI := A.sectionAlgebra W
      Algebra.trdeg ℂ (ℂ ⊗[F] Γ(A.toOver.left, W)) ≤ A.dim

def localSectionsInvertibleDerivative : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety2 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.points2 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety2.IsNormalizedUniformization t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens) (_ : Nonempty W), IsAffineOpen W → ∀ z₀ : Fin A.dim → ℂ,
      (∀ᶠ z in 𝓝 z₀, ⊤ ≤ (Additive.toMul (A.scaledMatrixUniformization u N M z)).left ⁻¹ᵁ W) →
      ∃ (s : Fin A.dim → Γ(A.toOver.left, W)) (L : (Fin A.dim → ℂ) ≃L[ℂ] (Fin A.dim → ℂ)),
        HasStrictFDerivAt (fun z i =>
          AbelianVariety2.sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W (s i))
          (L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ)) z₀

def complexAffineTrdegReduction : Prop :=
  complexAffineSectionsDomain → functionFieldTrdegBound → complexAffineSectionsTrdegBound

def affineChartCriteriaReduction : Prop :=
  complexAffineSectionsDomain → complexAffineSectionsTrdegBound → localSectionsInvertibleDerivative → sectionValueIndependence

end ArithmeticCore.AbelianHeights2
