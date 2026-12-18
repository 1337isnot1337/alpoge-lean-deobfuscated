/- Reading edition
Defines axioms for a subgroup framework with a descending filtration and conjugating
elements. States propositions asserting either lowness or periodicity of orbits, and
transport of equal values under automorphic actions.
-/

import P.PureShimura.P.PrimePowerLevelAndFrobeniusAssembly
import P.PureShimura.G.GoodReductionIntermediateStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.keyEstimate
open Matrix PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.ModPFrobenius PureShimura2.Lattice3

structure FrameworkConditions {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  left_combined_of_linear_input : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  relfinrank_bounds_of_orbit_card : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  conj_mem4 : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  hundred_le_lam : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def LowerOrPeriodicOrbit : Prop := ForAllLevelData fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, StructuralData p r x s δ Φ φ → m.CoordinatesIn AlgNumbers x → PrimeFieldClosure2 m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → Lower2 m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.sameValueAt V m.Γ (η N • x) (η 0 • x)
def hKDLeW : Prop := ForAllLevelData fun _ m _ V p _ _ _ _ r _ => m.MonomialRadical V → ∀ s g Φ φ A y y', CongruenceData p s g Φ r r φ → finiteIndex m m g⁻¹ ≤ p + 1 → logT m A → m.EtaleIdentityChart V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.CoordinatesIn AlgNumbers y → m.CoordinatesIn AlgNumbers y' → m.sameValueAt V A y y' → m.CoordinateFamily V (s • g • y) →
    m.CoordinateFamily V (s • g • y') → m.sameValueAt V A (s • g • y) (s • g • y')
def ThetaHeightBoundOfGeneratingSet : Prop := ForAllLevelData fun _ m _ V p _ _ _ _ r _ => m.MonomialRadical V → ∀ x s δ Φ φ Δ 𝒦 𝒥, StructuralData p r x s δ Φ φ → m.CoordinatesIn AlgNumbers x → PrimeFieldClosure2 m V Δ →
  FrameworkConditions m.Γ Δ 𝒦 𝒥 δ → (∀ i, finiteIndex m m (δ i)⁻¹ ≤ p + 1) → (∀ j, logT m (m.Γ ⊓ 𝒥 j) ∧ m.EtaleIdentityChart V (m.Γ ⊓ 𝒥 j)) → Lower2 m V Δ x
def QuadraticFieldExtensionBound : Prop := forAllPeriodPoints fun _ 𝔱 ρ M T o m => FunctionalTranscendence fun r _ => HasBoundedProjectiveCoords fun p v => ∀ (δ : Fin T.n → T.G) Δ, IsMatrixPreimageSubgroup o (PrimePowerDegreeLevelOne _ r M) Δ →
  (∀ j, normProduct.DiagonalTorsion v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, FrameworkConditions m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, logT m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end PureShimura2.keyEstimate
