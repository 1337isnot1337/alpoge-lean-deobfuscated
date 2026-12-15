/- Reading edition
Defines when iterated derivative norms are independent of the chosen log chart
representing the same form, and a uniform existence statement for bounded weights and
derivative families.
-/

import P.Varieties.L.LogChartPatchesAndIteratedMaps

noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2

def PatchAgreement {σ : ChartIndexData} {A J' : Type} [CommRing A] (G' : J' → Poly2 σ.N' A) (P P₂ : PatchPolynomials σ A) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) x, On2 (gen G') φ x → ∀ β β', eval₂ φ x (P.h β) ≠ 0 → eval₂ φ x (P₂.h β') ≠ 0 →
    ∀ w, (∀ a, w a ∈ tangent2 (gen G') φ x) → P₂.liftValue φ β' x w = P.liftValue φ β x w

def DerivativeNormInvariance {σ : ChartIndexData} (J : Type) {J' : Type} (ϑ : IteratedDerivativeFamily σ J') : Prop := forAllCovers J J' fun p U _ G' P =>
  ∀ (G₂ : (Fin p → ℂ) → J → ComplexPolynomial σ.N) P₂, HolomorphicPatchFamily U G₂ G' P₂ → (∀ y ∈ U, PatchAgreement (G' y) (P y) (P₂ y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ), ‖iteratedFamilyDerivative ϑ G' P₂ y v‖ = ‖iteratedFamilyDerivative ϑ G' P y v‖

def UniformLogChartBounds : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : ChartIndexData) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : MultiplicationOperatorModel σ.N' J') (ϑ : IteratedDerivativeFamily σ J') (ν : (J' → ComplexPolynomial σ.N') → PatchPolynomials σ ℂ → ℝ),
    CurvedFormMetric (σ.r * σ.n) σ.d' 0 0 c θ ∧ IteratedMapBounds J u u' θ ϑ ν ∧ DerivativeNormInvariance J ϑ

end ProjectiveVarieties2
