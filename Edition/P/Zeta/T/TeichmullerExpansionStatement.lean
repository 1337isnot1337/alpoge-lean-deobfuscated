/- Reading edition
States that every Witt vector agrees modulo pⁿ with a finite sum of powers of p times
Teichmüller representatives of residue field elements.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Auxiliary.G.GramConeAxiomsAndCombinations
public import P.Auxiliary.O.OrthogonalBoxCommutation
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction.WittCoordinates2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

def teichmullerExpansionModPow : Prop := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (x : WittRing2 p), ∃ t : ℕ → PrimeFieldClosure p,
  (p : WittRing2 p) ^ n ∣ x - ∑ c ∈ Finset.range n, (p : WittRing2 p) ^ c * WittVector.teichmuller p (t c)

end ZetaTheory.WittFrameConstruction.WittCoordinates2
