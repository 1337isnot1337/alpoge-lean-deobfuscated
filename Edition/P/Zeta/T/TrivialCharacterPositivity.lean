/- Reading edition
Defines the indicator of the trivial character and the property that a class function
pairs nonnegatively with every positive-type kernel.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import P.Zeta.I.InducedCharacterStatements
public import P.Zeta.H.HeckeCharacterLFunctions
public import P.Zeta.G.GaloisCharacterHeckeRealization
public import P.Zeta.F.FrobeniusLogDerivativeData
public import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta

@[expose] public section

namespace ZetaTheory

open NumberField IsDedekindDomain

noncomputable section

open scoped Classical in
def trivialIndicator {H : Type*} [Group H] (ψ : H →* ℂˣ) : ℕ :=
  if ψ = 1 then 1 else 0

def isPositivityCompatible {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∀ θ : G → ℂ, isPositiveType θ → 0 ≤ (∑ g, θ g * χ g).re

end

end ZetaTheory
