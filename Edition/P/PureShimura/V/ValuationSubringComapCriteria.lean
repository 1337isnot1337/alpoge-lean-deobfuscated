/- Reading edition
Shows nontrivial valuation subrings of number fields are discrete valuation rings, and
that pulling back a valuation subring along a field map preserves the strict inequality
valuation below one.
-/

import P.PureShimura.I.IntegralityViaValuationSubrings

set_option autoImplicit false

namespace PureShimura2.AsympMonotone.T

theorem isDiscreteValuationRing_of_ne_top2 {K : Type*} [Field K] [NumberField K] (U : ValuationSubring K) (h : U ≠ ⊤) : IsDiscreteValuationRing U := by
  have mem : ∀ a : NumberField.RingOfIntegers K, algebraMap _ K a ∈ U := fun a =>
    mem_valuation_subring_of_integral3 (R := ℤ) a.2 U fun n => by simp
  set f : NumberField.RingOfIntegers K →+* U := (algebraMap _ K).codRestrict U.toSubring mem
  have hLocalizationMem : ∀ a s, s ∉ (IsLocalRing.maximalIdeal U).comap f → algebraMap _ K a * (algebraMap _ K s)⁻¹ ∈ U := fun a s hs => by
    have : U.valuation (algebraMap _ K s) = 1 := (U.valuation_eq_one_iff (f s)).mp (of_not_not hs)
    exact mul_mem (mem a) ((U.valuation_le_one_iff _).mp (by rw [map_inv₀, this, inv_one]))
  have ne : (IsLocalRing.maximalIdeal U).comap f ≠ ⊥ := fun e => h <| eq_top_iff.mpr fun x _ => by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := NumberField.RingOfIntegers K) x
    rw [div_eq_mul_inv]; exact hLocalizationMem a s fun m => nonZeroDivisors.ne_zero hs (e.le m)
  let P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) := ⟨_, inferInstance, ne⟩
  rw [← ValuationSubring.eq_of_le_of_ne_top (P.valuationSubringAtPrime K) (by rintro x ⟨a, s, hs, rfl⟩; exact hLocalizationMem a s hs) h]
  have : IsLocalization.AtPrime (P.valuationSubringAtPrime K) P.asIdeal :=
    Localization.subalgebra.isLocalization_ofField K P.asIdeal.primeCompl _
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ P.ne_bot _

theorem comap_valuation_lt_one_iff9 {E F : Type*} [Field E] [Field F] (U : ValuationSubring F) (f : E →+* F) (a : E) :
    (U.comap f).valuation a < 1 ↔ U.valuation (f a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

end PureShimura2.AsympMonotone.T
