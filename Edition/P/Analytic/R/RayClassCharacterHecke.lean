/- Reading edition
Packages a character of a finite ray norm quotient with nonzero modulus as a Hecke
character, supplying the multiplicativity, norm, vanishing, and principal-ideal sign
properties proved earlier.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayClassCharacterArithmetic

namespace Deduction2

namespace RayNormReciprocity

namespace ResidueRing

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def rayCharacterToHecke (hm : m ≠ ⊥) [Finite (RayNormQuotient K M m)] (χ : RayNormQuotient K M m →* ℂˣ) :
    HeckeCharacter K where
  toFun := idealCharacterOrZero χ
  modulus := m
  realSignPlaces := characterSigns χ
  modulus_ne_bot := hm
  map_top := characterArithmetic_top χ
  map_mul := characterArithmetic_mul χ
  norm_le_one := norm_characterArithmetic_le_one χ
  eq_zero_iff := characterArithmetic_eq_zero_iff χ
  map_span := characterArithmetic_span_principal χ

end ResidueRing

end RayNormReciprocity

end Deduction2
