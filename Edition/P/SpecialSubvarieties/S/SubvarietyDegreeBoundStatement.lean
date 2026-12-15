/- Reading edition
Defines the statement that every irreducible piece of an intersection inside a
theta-cut-out variety is itself cut out by theta equations of explicitly bounded degree.
-/

import P.AdditionalResults.E.ExplicitOptimalSubvarietyBounds

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.X
open Siegel2

def SubvarietyDegreeBound : Prop := ∀ g M, 0 < M → level2 g ∣ M → ∀ Γ : Subgroup (SubFamily g), (∀ γ : SubFamily g, CongruentMod M γ.1 1 → γ ∈ Γ) →
  ∀ V, Closed2 (forms2 Γ) V → ∀ δ D K, FinitelyGeneratedOfDegree2 D K → IsCutOutByThetaEquations K M δ V → ∀ W, Optimal2 (forms2 Γ) Γ V W →
    IsCutOutByThetaEquations Set.univ M (slotDegree 12 (SampleDomain g M δ 1 * D + M ^ (2 * g) + M + 65536)) W

end GrowthBounds.X
