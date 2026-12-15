/- Reading edition
For a cyclic extension, proves the Galois action on S-units has finite Tate cohomology and
computes its Herbrand quotient via local splitting factors and complexified real places.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.H.HerbrandQuotientShortExactSequence
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.G.GaloisStableUnitsAndNorms
import P.Analytic.H.HerbrandQuotientOfIntegralUnits
import P.Analytic.S.SUnitQuotientHerbrandFormula

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem sUnits_herbrandQuotient_eq (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    hasFiniteTateCohomology (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) (Module.finrank K M) ∧
      herbrandQuotient (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / primesAboveCount K M p : ℕ) : ℚ) * 2 ^ (complexifiedRealPlaces K M).card /
          Module.finrank K M := by
  classical
  have hSigmaFinrankPowEqOne : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := integralUnits_le_sUnits (K := K) (M := M) S
  set σA := restrictedUnitsEnd (galoisUnitsMap K M σ) (integralUnitsSubgroup M) (galoisUnits_mem_integralUnits σ) with hSigmaAux4
  set sigmaMap := restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ) with hSigmaAction4
  set localForm := quotientUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (integralUnitsSubgroup M) (galoisUnits_mem_sUnits S σ)
    (galoisUnits_mem_integralUnits σ) with hConstantMap
  let f : Additive (integralUnitsSubgroup M) →+ Additive (unitsCongruentAwayFrom K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (unitsCongruentAwayFrom K M S) →+
      Additive (unitsCongruentAwayFrom K M S ⧸ (integralUnitsSubgroup M).subgroupOf (unitsCongruentAwayFrom K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = sigmaMap (f a) := fun a => rfl
  have hGSigmaMap : ∀ b, g (sigmaMap b) = localForm (g b) := fun b => rfl
  have hSigmaMapIterate : ∀ (k : ℕ) (b : Additive (unitsCongruentAwayFrom K M S)),
      ((Additive.toMul ((⇑sigmaMap)^[k] b) : unitsCongruentAwayFrom K M S) : Mˣ) =
        galoisUnitsMap K M (σ ^ k) (Additive.toMul b : unitsCongruentAwayFrom K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change galoisUnitsMap K M σ ((Additive.toMul ((⇑sigmaMap)^[k] b) : unitsCongruentAwayFrom K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : sigmaMap ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑sigmaMap)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [hSigmaMapIterate, hSigmaFinrankPowEqOne]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (sigmaMap ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : localForm ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑localForm)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) hGSigmaMap (Module.finrank K M)) b]
    change g ((sigmaMap ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨hAAux, hABound⟩ := herbrandQuotient_integralUnits σ hσ
  obtain ⟨hCf, hCBound⟩ := sUnit_quotient_herbrand_formula σ hσ S hS
  obtain ⟨hBf, hBBound⟩ :=
    (herbrandQuotient_mul_of_short_exact σA sigmaMap localForm (Module.finrank K M) f g hf hg hfg hfσ hGSigmaMap hA hB hC).1 hAAux hCf
  refine ⟨hBf, hBBound.trans ?_⟩
  rw [show herbrandQuotient σA (Module.finrank K M) = _ from hABound,
    show herbrandQuotient localForm (Module.finrank K M) = _ from hCBound]
  ring

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
