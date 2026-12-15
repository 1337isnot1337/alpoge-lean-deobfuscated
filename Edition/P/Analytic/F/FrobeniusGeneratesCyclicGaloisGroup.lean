/- Reading edition
Assuming the cyclic ray norm lower bound, proves that Frobenius elements of unramified
primes coprime to any nonzero modulus generate the whole Galois group of a cyclic
extension.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.F.FrobeniusUnderTowersAndRootsOfUnity
import P.Analytic.A.AbelianFrobeniusCharacterization
import P.Analytic.S.SplitPrimesAndTrivialRayQuotient

namespace Deduction2

namespace RayNormReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

theorem closure_unramified_frobenius_eq_top (h₁ : cyclicRayNormLowerBound) {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (hc : IsCyclic Gal(L/K)) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) :
    Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ isRamifiedPrime K L p ∧
      IsCoprime p m ∧ arithmeticFrobeniusOrOne K L p = g} = ⊤ := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(L/K))
    exact fun a b => mul_comm a b
  set G' := Subgroup.closure {g : Gal(L/K) | ∃ p : Ideal (𝓞 K), p.IsMaximal ∧ ¬ isRamifiedPrime K L p ∧
      IsCoprime p m ∧ arithmeticFrobeniusOrOne K L p = g} with hG'
  by_contra hNonzero
  have hnorm : G'.Normal := ⟨fun n hn g => by rw [hab g n, mul_inv_cancel_right]; exact hn⟩
  set F := IntermediateField.fixedField G' with hF
  have hcF : IsCyclic Gal(F/K) :=
    isCyclic_of_surjective (AlgEquiv.restrictNormalHom F)
      (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := F) L)
  have hOneLtFinrank : 1 < Module.finrank K F := by
    have hpos : 0 < Module.finrank K F := Module.finrank_pos
    have hne1 : Module.finrank K F ≠ 1 := by
      intro h1
      rw [IntermediateField.finrank_eq_one_iff] at h1
      apply hNonzero
      rw [← IntermediateField.fixingSubgroup_fixedField G', ← hF, h1,
        IntermediateField.fixingSubgroup_bot]
    omega
  obtain ⟨modulusL, hModulusL, hPrimeIffL, -⟩ := h₁ K L hc
  obtain ⟨modulusF, hModulusF, hModulusFAux, hExtensionF⟩ := h₁ K F hcF
  set m' := modulusF * modulusL * m with hm'
  have hMPrimeNeBot : m' ≠ ⊥ := by
    simp only [hm', ne_eq, Ideal.mul_eq_bot, not_or]
    exact ⟨⟨hModulusF, hModulusL⟩, hm⟩
  have hmPrimeLeModulusF : m' ≤ modulusF := le_trans Ideal.mul_le_left Ideal.mul_le_left
  have hfin := hExtensionF m' hMPrimeNeBot hmPrimeLeModulusF
  have hGalComm : ∀ a b : Gal(F/K), a * b = b * a := by
    let _ := IsCyclic.commGroup (α := Gal(F/K))
    exact fun a b => mul_comm a b
  have hModulusValueLeOne : rayNormQuotientCard K F m' ≤ 1 := by
    apply rayNormQuotientCard_le_one_of_prime_norms
    intro p hp hCoprimeFactors2
    have hCoprimeFactors := hCoprimeFactors2
    rw [hm', IsCoprime.mul_right_iff, IsCoprime.mul_right_iff] at hCoprimeFactors
    obtain ⟨⟨hPF, hpL⟩, hPCoprimeRest⟩ := hCoprimeFactors
    have key : ∀ I : Ideal (𝓞 K), IsCoprime p I → ¬ I ≤ p := by
      intro I h hI
      rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.mpr hI] at h
      exact hp.ne_top h
    have hNotPrimeCondL : ¬ isRamifiedPrime K L p := fun h => key _ hpL ((hPrimeIffL p hp).mpr h)
    have hNotPrimeCondF : ¬ isRamifiedPrime K F p := fun h => key _ hPF ((hModulusFAux p hp).mpr h)
    have hmem : arithmeticFrobeniusOrOne K L p ∈ G' := Subgroup.subset_closure ⟨p, hp, hNotPrimeCondL, hPCoprimeRest, rfl⟩
    obtain ⟨Q, hQMaximal, hQLiesOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
    have hQp : Q.under (𝓞 K) = p := hQLiesOver.over.symm
    have hσ := isArithFrob_frobenius hab hp hNotPrimeCondL Q hQp
    have hres := isArithFrobAt_restrictNormal (F := F) Q _ hσ
    have h1 : (arithmeticFrobeniusOrOne K L p).restrictNormal F = 1 := by
      ext x
      rw [AlgEquiv.one_apply]
      have hc1 := AlgEquiv.restrictNormal_commutes (arithmeticFrobeniusOrOne K L p) F x
      change (((arithmeticFrobeniusOrOne K L p).restrictNormal F x : F) : L) = (x : L)
      change algebraMap F L ((arithmeticFrobeniusOrOne K L p).restrictNormal F x) = _
      rw [hc1]
      exact (IntermediateField.mem_fixedField_iff G' _).mp x.2 _ hmem
    rw [h1] at hres
    have : (Q.under (𝓞 F)).IsMaximal := by infer_instance
    have hQF : (Q.under (𝓞 F)).under (𝓞 K) = p := by rw [Ideal.under_under, hQp]
    have hFrobeniusEqOne : arithmeticFrobeniusOrOne K F p = 1 := by
      have h2 := frobenius_eq_of_isArithFrob hGalComm (Q.under (𝓞 F))
        (inertia_eq_bot_of_unramified hNotPrimeCondF _ hQF) 1 hres
      rwa [hQF] at h2
    obtain ⟨P, hPSpec, hPp, hPAux⟩ := exists_prime_norm_of_trivial_frob hGalComm hp hNotPrimeCondF hFrobeniusEqOne
    refine ⟨P, Ring.ne_bot_of_isMaximal_of_not_isField hPSpec (RingOfIntegers.not_isField F), ?_, hPAux⟩
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hc'
    have hle : m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P :=
      calc m'.map (algebraMap (𝓞 K) (𝓞 F)) ≤ P ⊔ m'.map (algebraMap (𝓞 K) (𝓞 F)) := le_sup_right
        _ = P := (hPSpec.eq_of_le hc' le_sup_left).symm
    rw [Ideal.map_le_iff_le_comap] at hle
    apply key m' hCoprimeFactors2
    rw [← hPp]
    exact hle
  omega

end

end RayNormReciprocity

end Deduction2
