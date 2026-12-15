/- Reading edition
Shows that two characters of an abelian Galois group whose Hecke realizations agree at all
primes outside a nonzero ideal must be equal.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.A.AbelianFrobeniusCharacterization
import P.Analytic.F.FrobeniusGeneratesCyclicGaloisGroup
import P.Analytic.F.FaithfulComplexCharactersOfCyclicGroups
import P.Analytic.C.CyclicRayNormQuotientLowerBound
import P.Analytic.F.FaithfulCharacterOnFixedField
import P.Analytic.F.FrobeniusAndInertiaRestriction
import P.Analytic.R.RamificationAndFrobeniusCharacterValues
import P.Analytic.R.RamifiedPrimesDivideDifferent

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem galois_character_eq_of_realizations_agree (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (χ χ' : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      (Chebotarev.realizingHeckeCharacter hr χ).toFun p = (Chebotarev.realizingHeckeCharacter hr χ').toFun p) :
    χ = χ' := by
  classical
  set ψ : Gal(K'/K) →* ℂˣ := χ * χ'⁻¹ with hPsiEq
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p → ¬ RayNormReciprocity.isRamifiedPrime K K' p →
      ψ (RayNormReciprocity.arithmeticFrobeniusOrOne K K' p) = 1 := by
    intro p hp hap hUnramified2
    obtain ⟨Q, hQMaximal2, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
    have hQ : Q.under (𝓞 K) = p := hQl.over.symm
    have hσ := RayNormReciprocity.isArithFrob_frobenius hab hp hUnramified2 Q hQ
    have hRamAtQ := RayNormReciprocity.inertia_eq_bot_of_unramified hUnramified2 Q hQ
    have e1 := (hr K K' χ).choose_spec.1 Q (RayNormReciprocity.arithmeticFrobeniusOrOne K K' p) hσ
    have e2 := (hr K K' χ').choose_spec.1 Q (RayNormReciprocity.arithmeticFrobeniusOrOne K K' p) hσ
    have hh := h p hp hap
    change (hr K K' χ).choose.toFun p = (hr K K' χ').choose.toFun p at hh
    rw [hQ] at e1 e2
    rw [e1, e2] at hh
    have triv : ∀ φ : Gal(K'/K) →* ℂˣ, ∀ g ∈ Q.inertia Gal(K'/K), φ g = 1 := by
      intro φ g hg
      rw [hRamAtQ] at hg
      rw [Subgroup.mem_bot.mp hg, map_one]
    rw [ite_eq_left_iff.mpr fun hn => absurd (triv χ) hn,
      ite_eq_left_iff.mpr fun hn => absurd (triv χ') hn] at hh
    have hχ : χ (RayNormReciprocity.arithmeticFrobeniusOrOne K K' p) = χ' (RayNormReciprocity.arithmeticFrobeniusOrOne K K' p) := Units.ext hh
    rw [hPsiEq, MonoidHom.mul_apply, MonoidHom.inv_apply, hχ, mul_inv_cancel]
  set S := (Chebotarev.ramified_primes_finite (K := K) (L := K')).toFinset with hS
  set m : Ideal (𝓞 K) := a * ∏ v ∈ S, v.asIdeal with hmDef
  have hm : m ≠ ⊥ := by
    rw [hmDef, Ne, Ideal.mul_eq_bot, not_or]
    refine ⟨ha, ?_⟩
    rw [← Submodule.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.mpr fun v _ => by rw [Submodule.zero_eq_bot]; exact v.ne_bot
  have good : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsCoprime p m →
      ¬ a ≤ p ∧ ¬ RayNormReciprocity.isRamifiedPrime K K' p := by
    intro p hp hcop
    rw [Ideal.isCoprime_iff_sup_eq] at hcop
    have hmp : ¬ m ≤ p := by
      intro hle
      rw [sup_eq_left.mpr hle] at hcop
      exact hp.ne_top hcop
    refine ⟨fun hap => hmp (le_trans Ideal.mul_le_left hap), fun hUnramified2 => hmp ?_⟩
    have hpb : p ≠ ⊥ := Ideal.IsMaximal.ne_bot_of_isIntegral_int p
    let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) := ⟨p, hp.isPrime, hpb⟩
    have hVMemS : v ∈ S := by
      rw [hS, Set.Finite.mem_toFinset]
      intro Q hQMaximal2 hQ
      have := hQMaximal2
      change Q.under (𝓞 K) = p at hQ
      have hr' := hUnramified2
      rw [← hQ] at hr'
      exact (RayNormReciprocity.IntermediateField2.isRamifiedPrime_under_iff_inertia_ne_bot Q).mp hr'
    refine le_trans Ideal.mul_le_right (le_trans Ideal.prod_le_inf ?_)
    exact Finset.inf_le (f := fun v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => v.asIdeal) hVMemS
  have hc : IsCyclic Gal(↥(RayNormReciprocity.IntermediateField2.characterFixedField ψ)/K) :=
    RayNormReciprocity.isCyclic_of_injective_complexCharacter _ (RayNormReciprocity.IntermediateField2.inducedCharacter_injective ψ)
  have hReciprocityAtM := RayNormReciprocity.closure_unramified_frobenius_eq_top RayNormReciprocity.cyclic_ray_norm_lower_bound hc m hm
  have hGalMapTrivial : ∀ g : Gal(↥(RayNormReciprocity.IntermediateField2.characterFixedField ψ)/K), RayNormReciprocity.IntermediateField2.inducedFaithfulCharacter ψ g = 1 := by
    intro g
    have hg : g ∈ Subgroup.closure {g : Gal(↥(RayNormReciprocity.IntermediateField2.characterFixedField ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ RayNormReciprocity.isRamifiedPrime K (RayNormReciprocity.IntermediateField2.characterFixedField ψ) p ∧ IsCoprime p m ∧
        RayNormReciprocity.arithmeticFrobeniusOrOne K (RayNormReciprocity.IntermediateField2.characterFixedField ψ) p = g} := by
      rw [hReciprocityAtM]; exact Subgroup.mem_top g
    have hle : Subgroup.closure {g : Gal(↥(RayNormReciprocity.IntermediateField2.characterFixedField ψ)/K) | ∃ p : Ideal (𝓞 K),
        p.IsMaximal ∧ ¬ RayNormReciprocity.isRamifiedPrime K (RayNormReciprocity.IntermediateField2.characterFixedField ψ) p ∧ IsCoprime p m ∧
        RayNormReciprocity.arithmeticFrobeniusOrOne K (RayNormReciprocity.IntermediateField2.characterFixedField ψ) p = g} ≤ (RayNormReciprocity.IntermediateField2.inducedFaithfulCharacter ψ).ker := by
      rw [Subgroup.closure_le]
      rintro _ ⟨p, hp, hPExtra, hcop, rfl⟩
      obtain ⟨hap, hUnramified2⟩ := good p hp hcop
      obtain ⟨Q, hQMaximal2, hQl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K') p
      have hQ : Q.under (𝓞 K) = p := hQl.over.symm
      have hσ := RayNormReciprocity.isArithFrob_frobenius hab hp hUnramified2 Q hQ
      have hτ := RayNormReciprocity.IntermediateField2.isArithFrobAt_restrictNormal2 (RayNormReciprocity.IntermediateField2.characterFixedField ψ) hσ
      have hQF : (Q.under (𝓞 (RayNormReciprocity.IntermediateField2.characterFixedField ψ))).under (𝓞 K) = p := by
        rw [Ideal.under_under]; exact hQ
      rw [← hQF] at hPExtra
      have e := RayNormReciprocity.IntermediateField2.character_iterateFrobenius_eq_arithFrob (RayNormReciprocity.IntermediateField2.inducedFaithfulCharacter ψ) hPExtra hτ
      rw [hQF] at e
      rw [SetLike.mem_coe, MonoidHom.mem_ker, e, RayNormReciprocity.IntermediateField2.inducedCharacter_restrict_eq]
      exact key p hp hap hUnramified2
    exact hle hg
  have hψ : ψ = 1 := by
    ext1 σ
    rw [MonoidHom.one_apply, ← RayNormReciprocity.IntermediateField2.inducedCharacter_restrict_eq ψ σ]
    exact hGalMapTrivial _
  ext1 σ
  have := DFunLike.congr_fun hψ σ
  rw [hPsiEq, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.one_apply] at this
  exact mul_inv_eq_one.mp this

end

end Deduction2.ZetaDivisibility
