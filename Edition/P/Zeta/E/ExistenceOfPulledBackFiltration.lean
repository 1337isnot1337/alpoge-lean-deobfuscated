/- Reading edition
States that a finite-degree filtration admits a pullback along a coprime pair over ℤ/p.
The pullback has rerouted generic fibers, degree scaled by the pair degree, weighted local
pairing bounds, and unchanged Gram values and norm.
-/

module
public import P.Zeta.P.PullbackFiltrationInvariants

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)}

theorem exists_finite_degree_projective_pullback (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g) {ξ : FrobeniusProjectiveFiltration p M}
    (hξ : ξ.HasFiniteDegree2) :
    ∃ η : FrobeniusProjectiveFiltration p M, η.HasFiniteDegree2 ∧ (∀ s, η.eval2 s = ξ.eval2 (projectiveMapOverClosure f g s)) ∧ η.degree4 ≤ pairDegree f g * ξ.degree4 ∧
      (∀ (s : OnePoint (PrimeFieldClosure p)) (z : M.F),
        (ramificationOrder f g s : ℝ) * ProjectiveFiltration.localPairing (projectiveMapOverClosure f g s) z ξ ≤ ProjectiveFiltration.localPairing s ((ramificationOrder f g s : ℝ≥0) • z) η) ∧
      (∀ u : M.F, pairing2 (ProjectiveFiltration.constantLift _ u) η = pairing2 (ProjectiveFiltration.constantLift _ u) ξ) ∧ norm2 η = norm2 ξ :=
  ⟨pullbackFiltration f g hfg hδ ξ, hasFiniteDegree_pullbackFiltration f g hfg hδ hξ, genericFiber_pullbackFiltration f g hfg hδ ξ, degree_pullbackFiltration_le f g hfg hδ hξ,
    localPairing_pullbackFiltration f g hfg hδ hξ, gram_constantLift_pullbackFiltration f g hfg hδ ξ, normFromZero_pullbackFiltration f g hfg hδ ξ⟩

end ZetaTheory.WeightedSupport2
