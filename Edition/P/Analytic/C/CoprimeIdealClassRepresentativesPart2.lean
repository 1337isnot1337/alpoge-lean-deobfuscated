/- Reading edition
Shows every nonzero ideal class contains ideals coprime to a given modulus, and finds
finitely many unramified primes away from m whose products represent all classes in both
fields.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.R.RamifiedPrimesFiniteness

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

open scoped nonZeroDivisors

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem exists_coprime_ideal_in_class {R : Type*} [CommRing R] [IsDedekindDomain R] (N I : Ideal R)
    (hI : I ≠ ⊥) (hNNe : N ≠ ⊥) : ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * I = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
  by_cases hN : N = ⊤
  · exact ⟨I, 1, 1, one_ne_zero, one_ne_zero, hI, rfl, by rw [hN, sup_top_eq]⟩
  obtain ⟨b, hBMem, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨J', hJ'⟩ : I ∣ Ideal.span {b} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem I).mpr hBMem)
  have hJPrimeNeBot : J' ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hJ'
    exact hb hJ'
  have h1 : J' ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hN1 : N ≠ 0 := by rwa [Ideal.zero_eq_bot]
  have hL : J' * N ≠ 0 := mul_ne_zero h1 hN1
  obtain ⟨c, hc⟩ := IsDedekindDomain.exists_sup_span_eq (Ideal.mul_le_left : J' * N ≤ J') hL
  have hCMemJPrime : c ∈ J' := hc ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self c)
  obtain ⟨J, hIndexJ⟩ : J' ∣ Ideal.span {c} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hCMemJPrime)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have h2 : J' * N = J' * 1 := by
      rw [mul_one]
      simpa using hc
    exact hN (by simpa using mul_left_cancel₀ h1 h2)
  refine ⟨J, c, b, hc0, hb, ?_, ?_, ?_⟩
  · rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hIndexJ
    exact hc0 hIndexJ
  · rw [hIndexJ, hJ']
    ring
  · by_contra H
    obtain ⟨P, hP, hJP⟩ := Ideal.exists_le_maximal _ H
    have h3 : J' ≤ J' * P := by
      calc J' = J' * N ⊔ Ideal.span {c} := hc.symm
        _ ≤ J' * P := by
          refine sup_le (Ideal.mul_mono_right (le_trans le_sup_right hJP)) ?_
          rw [hIndexJ]
          exact Ideal.mul_mono_right (le_trans le_sup_left hJP)
    obtain ⟨K0, hK0⟩ := Ideal.dvd_iff_le.mpr h3
    have h4 : J' * 1 = J' * (P * K0) := by
      rw [mul_one, ← mul_assoc]
      exact hK0
    have h5 := mul_left_cancel₀ h1 h4
    apply hP.ne_top
    rw [eq_top_iff, ← Ideal.one_eq_top, h5]
    exact Ideal.mul_le_left

private theorem exists_coprime_class_representatives {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Fintype (ClassGroup R)] (N : Ideal R) (hNNe : N ≠ ⊥) :
    ∃ S : Finset (Ideal R), (∀ J ∈ S, J ≠ ⊥ ∧ J ⊔ N = ⊤) ∧ ∀ I : Ideal R, I ≠ ⊥ →
      ∃ J ∈ S, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ Ideal.span {a} * I = Ideal.span {b} * J := by
  classical
  have hr : ∀ c : ClassGroup R, ∃ repIdeal : (Ideal R)⁰, ClassGroup.mk0 repIdeal = c :=
    fun c => ClassGroup.mk0_surjective c
  choose repIdeal hI0 using hr
  have hk : ∀ c : ClassGroup R, ∃ (J : Ideal R) (a b : R), a ≠ 0 ∧ b ≠ 0 ∧ J ≠ ⊥ ∧
      Ideal.span {a} * (repIdeal c : Ideal R) = Ideal.span {b} * J ∧ J ⊔ N = ⊤ := by
    intro c
    refine exists_coprime_ideal_in_class N _ ?_ hNNe
    have := nonZeroDivisors.coe_ne_zero (repIdeal c)
    rwa [Ideal.zero_eq_bot] at this
  choose J a b ha hb hIndexJ he hcop using hk
  refine ⟨Finset.univ.image J, ?_, ?_⟩
  · intro imageElem h
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hIndexJ c, hcop c⟩
  · intro I hI
    have hI' : I ∈ (Ideal R)⁰ := mem_nonZeroDivisors_of_ne_zero (by rwa [Ideal.zero_eq_bot])
    obtain ⟨x, y, hx, hy, hxy⟩ :=
      ClassGroup.mk0_eq_mk0_iff.mp (hI0 (ClassGroup.mk0 ⟨I, hI'⟩)).symm
    refine ⟨J (ClassGroup.mk0 ⟨I, hI'⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
      a (ClassGroup.mk0 ⟨I, hI'⟩) * x, y * b (ClassGroup.mk0 ⟨I, hI'⟩),
      mul_ne_zero (ha _) hx, mul_ne_zero hy (hb _), ?_⟩
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      mul_assoc, hxy, mul_assoc, ← he]
    ring

theorem exists_unramified_primes_avoiding_modulus (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) : ∃ T : Finset (Ideal (𝓞 K)),
    (∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p ∧ ¬ isRamifiedPrime K M p) ∧
    HasSupportedIdealRepresentatives M (fun Q => Q.under (𝓞 K) ∈ T) ∧ HasSupportedIdealRepresentatives K (· ∈ T) := by
  classical
  obtain ⟨inertiaPlaces, hInertiaPlaces⟩ := exists_finset_ramified_primes (K := K) (M := M)
  have hNeBot2 : ∀ p ∈ inertiaPlaces, p ≠ ⊥ := fun p hp =>
    Ring.ne_bot_of_isMaximal_of_not_isField ((hInertiaPlaces p).mp hp).1 (NumberField.RingOfIntegers.not_isField K)
  set baseIdeal : Ideal (𝓞 K) := m * ∏ p ∈ inertiaPlaces, p with hN3
  have hNKNeBot : baseIdeal ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot, hN3]
    refine mul_ne_zero (by rwa [Ideal.zero_eq_bot]) ?_
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Ideal.zero_eq_bot]
    exact hNeBot2 p hp
  set mappedIdeal : Ideal (𝓞 M) := baseIdeal.map (algebraMap (𝓞 K) (𝓞 M)) with hNM
  have hMappedIdealNeBot : mappedIdeal ≠ ⊥ := by
    rw [hNM, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact hNKNeBot
  obtain ⟨baseLift, hSetKSub, hSetKSpec⟩ := exists_coprime_class_representatives baseIdeal hNKNeBot
  obtain ⟨extensionLift, hLSub, hLSpec⟩ := exists_coprime_class_representatives mappedIdeal hMappedIdealNeBot
  have key : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ baseIdeal ≤ p → ¬ m ≤ p ∧ ¬ isRamifiedPrime K M p :=
    fun p hp h => ⟨fun hm => h (le_trans Ideal.mul_le_left hm), fun hr => h (le_trans
      Ideal.mul_le_right (Ideal.dvd_iff_le.mp
        (Finset.dvd_prod_of_mem (fun q => q) ((hInertiaPlaces p).mpr ⟨hp, hr⟩))))⟩
  refine ⟨baseLift.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset) ∪
    extensionLift.biUnion (fun J => (UniqueFactorizationMonoid.normalizedFactors J).toFinset.image
      (fun Q => Q.under (𝓞 K))), ?_, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · obtain ⟨J, hIndexJ, hMem50⟩ := Finset.mem_biUnion.mp h
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hSetKSub J hIndexJ).1] at hMem50
      have hp0 : p ≠ ⊥ := fun h0 => (hSetKSub J hIndexJ).1 (eq_bot_iff.mpr (h0 ▸ hMem50.2))
      have hmax : p.IsMaximal := hMem50.1.isMaximal hp0
      refine ⟨hmax, key p hmax fun hN => hmax.ne_top ?_⟩
      rw [eq_top_iff, ← (hSetKSub J hIndexJ).2]
      exact sup_le hMem50.2 hN
    · obtain ⟨J, hIndexJ, hMem50⟩ := Finset.mem_biUnion.mp h
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hMem50
      rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hLSub J hIndexJ).1] at hQ
      have hQNeBot : Q ≠ ⊥ := fun h0 => (hLSub J hIndexJ).1 (eq_bot_iff.mpr (h0 ▸ hQ.2))
      have hQMaximal : Q.IsMaximal := hQ.1.isMaximal hQNeBot
      have hmax : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
      refine ⟨hmax, key _ hmax fun hN => hQMaximal.ne_top ?_⟩
      rw [eq_top_iff, ← (hLSub J hIndexJ).2]
      refine sup_le hQ.2 ?_
      rw [hNM, Ideal.map_le_iff_le_comap]
      exact hN
  · intro I hI
    obtain ⟨J, hIndexJ, a, b, ha, hb, he⟩ := hLSpec I hI
    refine ⟨J, a, b, ha, hb, (hLSub J hIndexJ).1, he, fun Q hQ hQDvd => ?_⟩
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨J, hIndexJ, Finset.mem_image.mpr ⟨Q, ?_, rfl⟩⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hLSub J hIndexJ).1]
    exact ⟨hQ.isPrime, hQDvd⟩
  · intro I hI
    obtain ⟨J, hIndexJ, a, b, ha, hb, he⟩ := hSetKSpec I hI
    refine ⟨J, a, b, ha, hb, (hSetKSub J hIndexJ).1, he, fun Q hQ hQDvd => ?_⟩
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨J, hIndexJ, ?_⟩)
    rw [Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff (hSetKSub J hIndexJ).1]
    exact ⟨hQ.isPrime, hQDvd⟩

end NormIndex

end RayNormReciprocity

end Deduction2
