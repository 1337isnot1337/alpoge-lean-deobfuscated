/- Reading edition
Shows that if every integer of a field satisfies a rational-prime power congruence modulo
a prime above it, then that power equals some power of the residue field size.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
public import Mathlib.RingTheory.Ideal.Over

@[expose] public section

namespace ZetaTheory.LocalFactors.GaloisTowerTools

open NumberField IsDedekindDomain

variable {K : Type} [Field K] [NumberField K]

theorem exists_residue_power_of_frobenius_fix (v : HeightOneSpectrum (𝓞 K)) (p : HeightOneSpectrum (𝓞 ℚ))
    (hWitness : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal) (n : ℕ)
    (h : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal) :
    ∃ j, Nat.card (𝓞 K ⧸ v.asIdeal) ^ j = Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n := by
  classical
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  have : Finite (𝓞 ℚ ⧸ p.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ p.ne_bot
  let inst1 : Field (𝓞 ℚ ⧸ p.asIdeal) := Ideal.Quotient.field _
  let inst2 : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field _
  let fintypeQuot : Fintype (𝓞 ℚ ⧸ p.asIdeal) := Fintype.ofFinite _
  let fintypeQuotK : Fintype (𝓞 K ⧸ v.asIdeal) := Fintype.ofFinite _
  let quotAlgebra : Algebra (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) :=
    Ideal.Quotient.algebraQuotientOfLEComap hWitness.ge
  have hcard : Nat.card (𝓞 K ⧸ v.asIdeal) = Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^
      Module.finrank (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := 𝓞 ℚ ⧸ p.asIdeal) (V := 𝓞 K ⧸ v.asIdeal)]
  have hφ : FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) ^ n =
      1 := by
    ext x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      AlgEquiv.one_apply, ← Nat.card_eq_fintype_card]
    beta_reduce
    rw [← map_pow, ← sub_eq_zero, ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact h z
  have hdvd : Module.finrank (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal) ∣ n := by
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal)]
    exact orderOf_dvd_of_pow_eq_one hφ
  refine ⟨n / Module.finrank (𝓞 ℚ ⧸ p.asIdeal) (𝓞 K ⧸ v.asIdeal), ?_⟩
  rw [hcard, ← pow_mul, Nat.mul_div_cancel' hdvd]

end ZetaTheory.LocalFactors.GaloisTowerTools
