/- Reading edition
Defines conversions between two character structures preserving their data and laws, then
transports three results into the zeta zeros setting.
-/

import Mathlib
import P.Zeta.H.HeckeCharacterLFunctions
import P.Zeta.G.GaloisCharacterHeckeRealization
import P.Analytic.D.DedekindZetaCompletionSymmetry
import P.Analytic.H.HeckeContinuationAndGrowthAssembly
import P.Analytic.G.GaloisCharacterRealization

namespace Deduction2.Compatibility

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def toZetaCharacter (c : Deduction2.HeckeCharacter K) : ZetaTheory.HeckeCharacter K where
  toFun := c.toFun
  modulus := c.modulus
  realSignPlaces := c.realSignPlaces
  modulus_ne_bot := c.modulus_ne_bot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def fromZetaCharacter (c : ZetaTheory.HeckeCharacter K) : Deduction2.HeckeCharacter K where
  toFun := c.toFun
  modulus := c.modulus
  realSignPlaces := c.realSignPlaces
  modulus_ne_bot := c.modulus_ne_bot
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem dedekind_zeta_functional_equation : ZetaTheory.dedekindZetaFunctionalEquation := Deduction2.dedekind_zeta_functional_equation

theorem character_result : ZetaTheory.heckeAnalyticContinuation :=
  fun K _ _ c => Deduction2.character_result K (fromZetaCharacter c)

theorem exists_character_of_extension : ZetaTheory.galoisCharacterRealization := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := Deduction2.exists_character_of_extension K L ψ
  exact ⟨toZetaCharacter c, h1, h2⟩

end Deduction2.Compatibility
