/- Reading edition
Defines the class function on Gal(M/ℚ) obtained by restricting a Galois representation
character along restriction of automorphisms and inducing from the subgroup fixing K.
-/

module

public import P.Zeta.A.ArtinLogSeriesData

@[expose] public section

namespace ZetaTheory

open NumberField IsDedekindDomain

noncomputable section

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

variable (M) in
def inducedRestrictedCharacter (ρ : Representation ℂ Gal(L/K) V) : Gal(M/ℚ) → ℂ :=
  inducedFunction2 (fixingSubgroup3 K M) (pullbackClassFunction fun g : Gal(M/K) => representationTrace ρ (AlgEquiv.restrictNormalHom L g))

end

end ZetaTheory
