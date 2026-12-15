/- Reading edition
Proves that an extension of a Noetherian valuation ring by a valuation ring with separable
residue extension, under the given finiteness hypotheses, is essentially finite type and
formally étale.
-/

module
public import P.AbelianHeights.V.ValuationSmoothnessStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.chartOfGaussValuation

open IsLocalRing TensorProduct

public theorem valuation_ring_etale_of_separable : UnramifiedValuationEtale := by
  intro V O F K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmax hsep
  have hVKInj : Function.Injective (algebraMap V K) := by
    rw [IsScalarTower.algebraMap_eq V F K]
    exact (algebraMap F K).injective.comp (IsFractionRing.injective V F)
  have hOKInj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hVOInj : Function.Injective (algebraMap V O) := by
    intro a b h
    apply hVKInj
    rw [IsScalarTower.algebraMap_apply V O K, h, ← IsScalarTower.algebraMap_apply]
  have : Module.IsTorsionFree V O := Module.isTorsionFree_iff_algebraMap_injective.2 hVOInj
  have : IsIntegrallyClosed O := (ValuationRing.integers O K).isIntegrallyClosed
  have : Module.Flat V O := inferInstance
  let C := integralClosure V K
  have : Module.Finite V C := IsIntegralClosure.finite V F K C
  have : Algebra.FinitePresentation V C := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  have : IsDedekindDomain C := IsIntegralClosure.isDedekindDomain V F K C
  have hC : ∀ c : C, ∃ y : O, algebraMap O K y = c := fun c =>
    IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.tower_top (A := O) c.2)
  choose liftFun hLiftEq30 using hC
  let ι : C →+* O :=
    { toFun := liftFun
      map_one' := hOKInj (by rw [hLiftEq30, map_one]; rfl)
      map_mul' := fun a b => hOKInj (by rw [map_mul, hLiftEq30, hLiftEq30, hLiftEq30]; rfl)
      map_zero' := hOKInj (by rw [hLiftEq30, map_zero]; rfl)
      map_add' := fun a b => hOKInj (by rw [map_add, hLiftEq30, hLiftEq30, hLiftEq30]; rfl) }
  have hι : ∀ c : C, algebraMap O K (ι c) = algebraMap C K c := hLiftEq30
  let : Algebra C O := ι.toAlgebra
  have : IsScalarTower V C O := IsScalarTower.of_algebraMap_eq fun v => hOKInj (by
    show algebraMap O K (algebraMap V O v) = algebraMap O K (ι (algebraMap V C v))
    rw [hι, ← IsScalarTower.algebraMap_apply V O K]
    rfl)
  let P : Ideal C := (maximalIdeal O).comap ι
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hunit : ∀ s : C, s ∉ P → IsUnit (ι s) := fun s hs => by
    by_contra h
    exact hs (show ι s ∈ maximalIdeal O from (mem_maximalIdeal _).2 h)
  have : IsLocalization P.primeCompl O := by
    refine ⟨fun s => hunit s s.2, fun y => ?_, fun {a b} h => ⟨1, ?_⟩⟩
    · by_cases hP : P = ⊥
      · obtain ⟨n, d, hd, e⟩ := IsFractionRing.div_surjective (A := C) (algebraMap O K y)
        have hdNeZero : d ≠ 0 := nonZeroDivisors.ne_zero hd
        refine ⟨(n, ⟨d, fun h => hdNeZero (by rw [hP] at h; exact Ideal.mem_bot.1 h)⟩), hOKInj ?_⟩
        show algebraMap O K (y * ι d) = algebraMap O K (ι n)
        rw [map_mul, hι, hι, ← e, div_mul_cancel₀]
        exact (map_ne_zero_iff _ (IsFractionRing.injective C K)).2 hdNeZero
      · let v : IsDedekindDomain.HeightOneSpectrum C := ⟨P, inferInstance, hP⟩
        obtain ⟨n, d, h | h⟩ := v.exists_primeCompl_mul_eq_or_mul_eq (K := K) (algebraMap O K y)
        · refine ⟨(n, d), hOKInj ?_⟩
          show algebraMap O K (y * ι d) = algebraMap O K (ι n)
          rw [map_mul, hι, hι]; exact h
        · have h' : y * ι n = ι d := hOKInj (by rw [map_mul, hι, hι]; exact h)
          by_cases hn : n ∈ P
          · exfalso
            have hm : y * ι n ∈ maximalIdeal O := Ideal.mul_mem_left _ _ hn
            rw [h', mem_maximalIdeal] at hm
            exact hm (hunit d d.2)
          · exact ⟨(d, ⟨n, hn⟩), h'⟩
    · have : a = b := IsFractionRing.injective C K (by
        rw [← hι, ← hι]; exact congrArg (algebraMap O K) h)
      rw [this]
  have : Algebra.EssFiniteType C O := Algebra.EssFiniteType.of_isLocalization (S := O) P.primeCompl
  have : Algebra.EssFiniteType V O := Algebra.EssFiniteType.comp V C O
  have hUnramified : Algebra.FormallyUnramified V O := by
    have := hsep
    exact Algebra.FormallyUnramified.of_map_maximalIdeal hmax
  have : Algebra.FormallyEtale (ResidueField V) (ResidueField V ⊗[V] O) :=
    Algebra.FormallyEtale.of_formallyUnramified_of_field _ _
  have : Algebra.FormallySmooth V O :=
    Algebra.FormallySmooth.of_formallySmooth_residueField_tensor (P := C) P.primeCompl
  exact ⟨inferInstance, Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth.mpr
    ⟨hUnramified, inferInstance⟩⟩

end ArithmeticCore.AbelianHeights2.Neron2.chartOfGaussValuation
