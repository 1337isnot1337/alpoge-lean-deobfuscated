/- Reading edition
Shows that at an unramified prime the local norm index is at least the degree divided by
the number of primes above, using valuations of norms divisible by the inertia degree.
-/

import Mathlib
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.F.FrobeniusAtUnramifiedPrimes
import P.Analytic.L.LocalNormIndexUpperBound

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace CyclicFiltration

open scoped TensorProduct

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem relNorm_factor_inertia_power (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (I : Ideal (𝓞 M))
    (hI : I ≠ ⊥) : ∃ (m : ℕ) (J : Ideal (𝓞 K)),
      Ideal.relNorm (𝓞 K) I = p ^ (p.inertiaDegIn (𝓞 M) * m) * J ∧ ¬ J ≤ p := by
  rw [← Ideal.prod_normalizedFactors_eq_self hI]
  refine Multiset.prod_induction (fun I => ∃ (m : ℕ) (J : Ideal (𝓞 K)),
      Ideal.relNorm (𝓞 K) I = p ^ (p.inertiaDegIn (𝓞 M) * m) * J ∧ ¬ J ≤ p) _ ?_ ?_ ?_
  · rintro a b ⟨m₁, J₁, h₁, n₁⟩ ⟨m₂, J₂, h₂, n₂⟩
    refine ⟨m₁ + m₂, J₁ * J₂, ?_, ?_⟩
    · rw [map_mul, h₁, h₂, mul_add, pow_add]
      ring
    · intro h
      rcases hp.isPrime.mul_le.mp h with h | h
      · exact n₁ h
      · exact n₂ h
  · refine ⟨0, 1, ?_, ?_⟩
    · simp
    · rw [Ideal.one_eq_top, top_le_iff]
      exact hp.ne_top
  · intro Q hQ
    have hQ' : Q ≠ ⊥ := UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hQ
    rw [Ideal.mem_normalizedFactors_iff hI] at hQ
    have : Q.IsPrime := hQ.1
    have : Q.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hQ' hQ.1
    have hMax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
    rw [Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K))]
    by_cases hP : Q.under (𝓞 K) = p
    · have : Q.LiesOver p := ⟨hP.symm⟩
      refine ⟨1, 1, ?_, ?_⟩
      · rw [Ideal.inertiaDegIn_eq_inertiaDeg p Q Gal(M/K), hP]
        simp
      · rw [Ideal.one_eq_top, top_le_iff]
        exact hp.ne_top
    · refine ⟨0, Q.under (𝓞 K) ^ Q.inertiaDeg (𝓞 K), by simp, ?_⟩
      intro h
      exact hP (hMax.eq_of_le hp.ne_top (hp.isPrime.le_of_pow_le h))

private theorem intValuation_eq_of_span_factor (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (c : 𝓞 K)
    (k : ℕ) (J : Ideal (𝓞 K)) (hc : Ideal.span {c} = v.asIdeal ^ k * J) (hIndexJ : ¬ J ≤ v.asIdeal) :
    v.intValuation c = WithZero.exp (-(k : ℤ)) := by
  apply le_antisymm
  · rw [IsDedekindDomain.HeightOneSpectrum.intValuation_le_pow_iff_dvd, hc]
    exact dvd_mul_right _ _
  · rw [IsDedekindDomain.HeightOneSpectrum.exp_le_intValuation_iff_emultiplicity_le, hc,
      emultiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime),
      emultiplicity_pow_self_of_prime (Ideal.prime_of_isPrime v.ne_bot v.isPrime),
      emultiplicity_eq_zero.mpr (fun h => hIndexJ (Ideal.le_of_dvd h))]
    simp

private noncomputable def valuationModHom (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ) :
    Kˣ →* Multiplicative (ZMod f) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (((v.valuation K (x : K)).log : ℤ) : ZMod f))
    (by
      intro x y
      have hx : v.valuation K (x : K) ≠ 0 := (Valuation.ne_zero_iff _).2 x.ne_zero
      have hy : v.valuation K (y : K) ≠ 0 := (Valuation.ne_zero_iff _).2 y.ne_zero
      simp only [Units.val_mul, map_mul, WithZero.log_mul hx hy, Int.cast_add, ofAdd_add])

private theorem valuationModHom_surjective (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ) :
    Function.Surjective (valuationModHom v f) := by
  intro z
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective (Multiplicative.toAdd z)
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  have hPiNe : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  refine ⟨(Units.mk0 π hPiNe) ^ (-m), ?_⟩
  rw [map_zpow]
  have h1 : valuationModHom v f (Units.mk0 π hPiNe) = Multiplicative.ofAdd ((-1 : ℤ) : ZMod f) := by
    simp [valuationModHom, hπ, WithZero.log_exp]
  rw [h1, ← ofAdd_zsmul]
  apply Multiplicative.toAdd.injective
  simp [← hm]

private theorem valuationModHom_ker_index (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (f : ℕ)
    (hf : f ≠ 0) : (valuationModHom v f).ker.index = f := by
  have : NeZero f := ⟨hf⟩
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (valuationModHom_surjective v f), Subgroup.card_top,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem inertiaDeg_dvd_norm_valuation (p : Ideal (𝓞 K)) [hp : p.IsMaximal] (hNonzero : p ≠ ⊥)
    (c : 𝓞 M) (hc : c ≠ 0) :
    ((p.inertiaDegIn (𝓞 M) : ℕ) : ℤ) ∣ ((⟨p, hp.isPrime, hNonzero⟩ : IsDedekindDomain.HeightOneSpectrum
      (𝓞 K)).valuation K (Algebra.norm K (algebraMap (𝓞 M) M c))).log ∧
      ((⟨p, hp.isPrime, hNonzero⟩ : IsDedekindDomain.HeightOneSpectrum
      (𝓞 K)).valuation K (Algebra.norm K (algebraMap (𝓞 M) M c))) ≠ 0 := by
  set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hNonzero⟩
  have hSpanNeBot : Ideal.span {c} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hc
  obtain ⟨m, J, hIndexJ, hJSpec⟩ := relNorm_factor_inertia_power (M := M) p (Ideal.span {c}) hSpanNeBot
  rw [Ideal.relNorm_singleton] at hIndexJ
  have hNormEq := intValuation_eq_of_span_factor v _ _ J hIndexJ hJSpec
  rw [← Algebra.algebraMap_intNorm (A := 𝓞 K) (B := 𝓞 M),
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, hNormEq, WithZero.log_exp]
  refine ⟨⟨-(m : ℤ), by push_cast; ring⟩, WithZero.coe_ne_zero⟩

theorem degree_div_primesAbove_le_localIndex (p : Ideal (𝓞 K)) (hp : p.IsMaximal)
    (hunr : ¬ isRamifiedPrime K M p) (k : ℕ) :
    Module.finrank K M / primesAboveCount K M p ≤ localUnitNormIndex K M p k := by
  have hNonzero : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  set v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hNonzero⟩ with hWitness
  set f := p.inertiaDegIn (𝓞 M) with hF4
  have hf : f ≠ 0 := Ideal.inertiaDegIn_ne_zero Gal(M/K) (p := p)
  have hnum : primesAboveCount K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [primesAboveCount, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight (fun Q => ?_))
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1.isPrime, ⟨h2.symm⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, h2.over.symm⟩
  have he : p.ramificationIdxIn (𝓞 M) = 1 := by
    obtain ⟨Q⟩ : Nonempty (p.primesOver (𝓞 M)) := inferInstance
    have := Q.2.1
    have := Q.2.2
    have : Q.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q.1 p
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx p Q.1 Gal(M/K)]
    apply (Deduction2.Chebotarev.inertia_trivial_iff_unramified (K := K)).mp
    by_contra h
    exact hunr ⟨Q.1, inferInstance, Q.2.2.over.symm, h⟩
  have hCardFormula := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)
  rw [he, one_mul, IsGalois.card_aut_eq_finrank] at hCardFormula
  have hg := IsDedekindDomain.primesOver_ncard_ne_zero p (𝓞 M)
  have hFinrankDivEqF : Module.finrank K M / primesAboveCount K M p = f := by
    rw [hnum, ← hCardFormula, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg)]
  rw [hFinrankDivEqF]
  have h0 : localUnitNormIndex K M p k ≠ 0 :=
    (higherUnits_sup_index_le (M := M) v k ⊤ (fun _ => Subgroup.mem_top _)).2
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero h0)
  have hle : localCongruenceSubgroup K p k ⊔ normSubgroup K M ≤ (valuationModHom v f).ker := by
    refine sup_le ?_ ?_
    · rw [localCongruenceSubgroup, Subgroup.closure_le]
      rintro a ⟨x, y, hx, hy, hxy, -⟩
      have hvx : v.valuation K (algebraMap (𝓞 K) K x) = 1 :=
        by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hx
      have hvy : v.valuation K (algebraMap (𝓞 K) K y) = 1 :=
        by
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
        exact IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr hy
      have ha : v.valuation K (a : K) = 1 := by
        have := congrArg (v.valuation K) hxy
        rw [map_mul] at this
        have e1 : v.valuation K (x : K) = 1 := hvx
        have e2 : v.valuation K (y : K) = 1 := hvy
        rw [e1, e2, mul_one] at this
        exact this
      show valuationModHom v f a = 1
      simp [valuationModHom, ha]
    · rintro _ ⟨y, rfl⟩
      show valuationModHom v f _ = 1
      obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (𝓞 M) (y : M)
      have hbNeZero : b ≠ 0 := nonZeroDivisors.ne_zero hb
      have hMapBNeZero : algebraMap (𝓞 M) M b ≠ 0 := by
        simpa using hbNeZero
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_div] at hab
        exact y.ne_zero hab.symm
      have hyb : (y : M) * algebraMap (𝓞 M) M b = algebraMap (𝓞 M) M a := by
        rw [← hab, div_mul_cancel₀ _ hMapBNeZero]
      have hN := congrArg (fun t => v.valuation K (Algebra.norm K t)) hyb
      simp only [map_mul] at hN
      obtain ⟨hNormA, hNormANeZero⟩ := inertiaDeg_dvd_norm_valuation (M := M) p hNonzero a ha0
      obtain ⟨hNormB, nb⟩ := inertiaDeg_dvd_norm_valuation (M := M) p hNonzero b hbNeZero
      have hny : v.valuation K (Algebra.norm K (y : M)) ≠ 0 := by
        intro h
        rw [h, zero_mul] at hN
        exact hNormANeZero hN.symm
      have hLogNormEq := congrArg WithZero.log hN
      rw [WithZero.log_mul hny nb] at hLogNormEq
      have hd : (f : ℤ) ∣ (v.valuation K (Algebra.norm K (y : M))).log := by
        have : (v.valuation K (Algebra.norm K (y : M))).log =
            (v.valuation K (Algebra.norm K (algebraMap (𝓞 M) M a))).log -
            (v.valuation K (Algebra.norm K (algebraMap (𝓞 M) M b))).log := by
          rw [← hLogNormEq]
          ring
        rw [this]
        exact dvd_sub hNormA hNormB
      simp only [valuationModHom, MonoidHom.mk'_apply, Units.coe_map, MonoidHom.coe_coe]
      rw [← ofAdd_zero]
      congr 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ f).mpr hd
  have := Subgroup.index_dvd_of_le hle
  rw [valuationModHom_ker_index v f hf] at this
  exact this

end CyclicFiltration

end NormIndex

end RayNormReciprocity

end Deduction2
