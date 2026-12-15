/- Reading edition
Proves congruence modulo pⁿ is transitive and uses Teichmüller word approximation to show
orbit points agree on vectors vanishing at zero that are congruent modulo p^(m+1).
-/

module

public import P.Zeta.O.OrbitLineLemmaStatements
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels ZetaTheory.WittFrameConstruction
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)

namespace OrbitPointCongruenceOfWordApproximation

theorem compatible_order_trans3 {p : ℕ} [Fact p.Prime] {n : ℕ} {u v w : WittCoordinateVector p} (huv : u.CompatibleOrder n v)
    (hvw : v.CompatibleOrder n w) : u.CompatibleOrder n w := fun l => by
  have h := dvd_add (huv l) (hvw l)
  rwa [sub_add_sub_cancel] at h

end OrbitPointCongruenceOfWordApproximation

theorem orbit_point_congr_of_word_approximation : OrbitPointCongruenceOfWordApproximation := by
  intro baseParam hExistence p _ m Ω κ X O w w' hw _ hc
  obtain ⟨u, hu, huw⟩ := hExistence p m w hw
  exact (baseParam p Ω _).2.1 _ _ (O.word u w hu huw) (O.word u w' hu (OrbitPointCongruenceOfWordApproximation.compatible_order_trans3 huw hc))

end ZetaTheory.WittFrameConstruction.WittCoordinates2.ProjectiveLineIndex
