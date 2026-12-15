/- Reading edition
Defines hypotheses on complex filtration families and weighted coefficient sets, then
formulates an effectiveness estimate and a one-dimensional constancy criterion.
-/

import P.GeometricBounds.A.AnalyticFiltrationModelsAndTowerData

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2

variable {X : Type} {n g : ℕ}

def logHeightFunction (C : X → SaturatedFiltration ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) : ℝ :=
  Real.log (exists_lattice_matrix_factorization (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x)

structure AnalyticFiltrationFamily [TopologicalSpace X] (U : BranchedDomain X n) (C : X → SaturatedFiltration ℂ g) (G : Finset ℕ) (ψ : X → ℝ) :
    Prop where
  pos : 0 < g
  fibre : ∀ x, (C x).IsStandard ∧ (C x).IsAdmissibleZeta ∧ (C x).MatchedGenerated ∧ (C x).order_nonpos_and_gap_encard_eq = G ∧ IsIntegrallyClosed (C x).ring
  hData27 : ∀ j w, U.IsRegularFunction fun x => (C x).c j w
  pairModel_property : U.IsAdmissibleFunction ψ
  model : ∀ σ, U.IsMeromorphicPuncturedDisk σ → ∃ N e C', importedIsModel (C ∘ σ) N e C' ∧ HasLogGrowth σ ψ (-e / N)

def IsNonvanishingWeightedSet (U : BranchedDomain X n) (C : X → SaturatedFiltration ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) : Prop :=
  0 < W ∧ (∀ p ∈ P, p.2 ∣ W) ∧ ∀ x ∈ U.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0

def WeightedCoefficientEffectivity : Prop := ∀ (n g W : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X (n + 1)) (C : X → SaturatedFiltration ℂ g)
  (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ)), U.IsConnectedFiniteCover → AnalyticFiltrationFamily U C G ψ → IsNonvanishingWeightedSet U C P W →
    ∀ ε > (0 : ℝ), U.Vojta (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - logHeightFunction C P W + ε • U.α)

def CurveRigidityOfNonpositiveWeight : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (U : BranchedDomain X 1) (C : X → SaturatedFiltration ℂ g) (G : Finset ℕ)
  (ψ : X → ℝ), U.IsConnectedFiniteCover → AnalyticFiltrationFamily U C G ψ → U.Le ψ 0 → ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, C x = C x'

end ArithmeticCore.MilnorWood2.Genus2
