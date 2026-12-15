/- Reading edition
Defines specialization of points over a subfield, holomorphic flow existence, a
factorization principle, families of analytic flows governed by polynomial vector fields,
and the ultrafilter arc dimension bound they imply.
-/

import P.Siegel.A.AbstractAtypicalIntersectionFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.G
open MvPolynomial Filter Topology
open Siegel2 (HasTranscendenceDegreeAtMost)

def IsSpecializationOver {σ : Type} (K : Subfield ℂ) (x x' : σ → ℂ) : Prop := ∀ f : MvPolynomial σ K, aeval x f = 0 → aeval x' f = 0
def HolomorphicFlowExists : Prop := ∀ (ι : Type) [Fintype ι] (F : (ι → ℂ) → ι → ℂ) (v : ι → ℂ), AnalyticAt ℂ F v →
  ∃ β : ℂ → ι → ℂ, β 0 = v ∧ ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt β (F (β s)) s
def TranscendenceData : Prop := ∀ (κ : Type) [Fintype κ] (K : Subfield ℂ) (p q : κ → ℂ) (e : ℕ) (y : Fin e → ℂ), IsAlgClosed K →
  AlgebraicIndependent (IntermediateField.adjoin K (Set.range p)) y →
  (∀ i, y i ∈ IntermediateField.adjoin K (Set.range p ∪ Set.range q)) → ∃ d : MvPolynomial κ K, aeval p d ≠ 0 ∧
    ∀ p' q', aeval p' d ≠ 0 → IsSpecializationOver K (Sum.elim p q) (Sum.elim p' q') → ∃ P : Ideal (MvPolynomial κ ℂ), P.IsPrime ∧
      e ≤ Siegel2.F.transcendenceRank2 P ∧ q' ∈ zeroLocus ℂ P ∧ ∀ q'' ∈ zeroLocus ℂ P, IsSpecializationOver K (Sum.elim p q) (Sum.elim p' q'')
structure AnalyticFamily {ι σ μ Λ : Type} [Fintype ι] [Fintype σ] [Fintype μ] (K : Subfield ℂ) (Ω : Set (ι → ℂ))
    (φ : Λ → (ι → ℂ) → σ → ℂ) (X : μ → (ι → ℂ) → ι → ℂ) (a : μ → σ → MvPolynomial σ K) : Prop where
  op : IsOpen Ω
  hAnalytic2 : (∀ l, AnalyticOnNhd ℂ (φ l) Ω) ∧ ∀ k, AnalyticOnNhd ℂ (X k) Ω
  span : ∀ v ∈ Ω, ∀ z, ∃ c : μ → ℂ, z = ∑ k, c k • X k v
  shiftDerivation : ∀ l k, ∀ v ∈ Ω, fderiv ℂ (φ l) v (X k v) = fun i => aeval (φ l v) (a k i)
  jet_block_map_eq_top : ∀ z, (∀ f : MvPolynomial σ K, (∀ l, ∀ v ∈ Ω, aeval (φ l v) f = 0) → aeval z f = 0) → ∃ l, ∃ v ∈ Ω, φ l v = z
def zariskiLimit : Prop := ∀ (ι σ μ Λ κ : Type) [Fintype ι] [Fintype σ] [Fintype μ] [Fintype κ] (K : Subfield ℂ) Ω
  (φ : Λ → (ι → ℂ) → σ → ℂ) (X : μ → (ι → ℂ) → ι → ℂ) a (e : κ → σ) (w : ℕ) (j : Fin (w + 1) → κ) (𝒰 : Ultrafilter ℕ)
  (l : ℕ → Λ) (s : ℕ → (Fin (w + 1) → ℂ) → ι → ℂ) (𝓔 : Set (MvPolynomial σ K)), Countable K → IsAlgClosed K → AnalyticFamily K Ω φ X a →
  (∀ᶠ n in (𝒰 : Filter ℕ), AnalyticAt ℂ (s n) 0 ∧ s n 0 ∈ Ω ∧ ∀ᶠ τ in 𝓝 0, (∀ f ∈ 𝓔, aeval (φ (l n) (s n τ)) f = 0) ∧
    ∀ i, φ (l n) (s n τ) (e (j i)) = φ (l n) (s n 0) (e (j i)) + τ i) →
  ∃ (l₀ : Λ) (β : ℂ → ι → ℂ), ∃ t₀ ∈ Metric.ball (0 : ℂ) 1, AnalyticOnNhd ℂ β (Metric.ball 0 1) ∧
    φ l₀ (β t₀) ∘ e ≠ φ l₀ (β 0) ∘ e ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, β t ∈ Ω ∧ ∀ f ∈ 𝓔, aeval (φ l₀ (β t)) f = 0) ∧
    ∃ b, HasTranscendenceDegreeAtMost b (fun t => φ l₀ (β t) ∘ e) ∧ ∀ᶠ n in (𝒰 : Filter ℕ), ∃ᶠ τ in 𝓝 0, ∃ Y : Set (κ → ℂ),
      zeroLocus ℂ (vanishingIdeal ℂ Y) = Y ∧
      (∀ q ∈ Y, IsSpecializationOver K (Sum.elim (φ l₀ (β 0) ∘ e) (φ l₀ (β t₀) ∘ e)) (Sum.elim (φ (l n) (s n τ) ∘ e) q) ∧
        ∃ P : Ideal (MvPolynomial κ ℂ), P.IsPrime ∧ b + w ≤ Siegel2.F.transcendenceRank2 P ∧ q ∈ zeroLocus ℂ P ∧ zeroLocus ℂ P ⊆ Y) ∧
      ∀ O ∈ 𝓝 (s n τ), ∀ g : MvPolynomial (Fin (w + 1)) ℂ, (∀ v ∈ O, (∀ f ∈ 𝓔, aeval (φ (l n) v) f = 0) →
        φ (l n) v ∘ e ∈ Y → eval (φ (l n) v ∘ e ∘ j) g = 0) → g = 0
def FlowBoundFromFactorization : Prop := Siegel2.F.domainAutomorphismProperties → HolomorphicFlowExists → TranscendenceData → zariskiLimit

end PureShimura2.G
