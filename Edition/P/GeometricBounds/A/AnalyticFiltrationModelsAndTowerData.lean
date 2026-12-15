/- Reading edition
Defines geometric integral closure, analytic models after power substitution, and
logarithmic growth conditions along punctured disks that enter the existence statement for
tower data.
-/

import P.GeometricBounds.S.SaturatedLaurentFiltrations
import P.GeometricBounds.M.MonodromyTowerHypotheses

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2

variable {X : Type} {n g : ℕ}

def SaturatedFiltration.IsGeometricallyNormal {R : Type} [CommRing R] (C : SaturatedFiltration R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def importedIsModel (C : ℂ → SaturatedFiltration ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → SaturatedFiltration ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).order_nonpos_and_gap_encard_eq = (C' 0).order_nonpos_and_gap_encard_eq ∧ (C' s).IsStandard) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).EquivariantBasisChanges (C' s) (s ^ e) (Φ s)

def AdaptedLiftModelGrowth [TopologicalSpace X] (U : BranchedDomain X n) (C : X → SaturatedFiltration ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.IsMeromorphicPuncturedDisk σ →
  (∃ N e C', importedIsModel (C ∘ σ) N e C' ∧ ¬ (C' 0).errorSubspace ∧ HasLogGrowth σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → HasLogGrowth σ θ 0)) ∧
  (HasLogGrowth σ θ 0 → ∃ N C', importedIsModel (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def TowerFromMarkedModelGrowth : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : SaturatedFiltration R g),
  0 < g → C.IsStandard → C.IsGeometricallyNormal → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    AdaptedLiftModelGrowth U (fun x => C.map (ρ x)) ψ θ → ∃ A : TowerConstants2 X, A.MonodromyTranslatesByGrowth U ψ ∧ A.TrivialMonodromyIffZeroSlope U θ

end ArithmeticCore.MilnorWood2.Genus2
