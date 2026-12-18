/- Reading edition
Bounds the index of the n-th power and local congruence subgroups, then realizes a
finite-order Hecke character by a Galois character of a Kummer extension avoiding a
prescribed prime set.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.G.GaloisCharacterRealization
import P.Analytic.A.AvoidingSetWithIdealRepresentatives
import P.Analytic.L.LocalPowerSUnitsAreGlobalPowers
import P.Analytic.L.LocalPowerCongruenceIndexBound
import P.Analytic.G.GlobalCongruenceIndexProductBound
import P.Analytic.N.NormProductOfIntegerEqualsPower
import P.Analytic.I.IndexMultiplicativityForJoins
import P.Analytic.M.ManyIndependentSUnits
import P.Analytic.P.PrimitiveRootForcesComplexPlaces
import P.Analytic.E.ExistenceOfKummerExtensions
import P.Analytic.K.KummerExtensionsAreAbelianOfExponentN
import P.Analytic.K.KummerUnramifiedAtCoprimePrimes
import P.Analytic.K.KummerDegreeLowerBound
import P.Analytic.W.WellDefinedRayClassRepresentation
import P.Analytic.F.FactoringCharactersThroughKummerQuotient
import P.Analytic.C.CharactersDeterminedByFrobenius
import P.Analytic.I.InjectiveCharacterMapIsSurjective
import P.Analytic.G.GlobalPowerCongruenceIndexFinite
import P.Analytic.R.RealizedCharacterAtUnramifiedPrimes
import P.Analytic.C.CosetRepresentativesAndSubgroupIndex

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private theorem ne_bot_of_is_maximal (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)

omit [NumberField K] in
private theorem prod_le_iff_mem (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (q : Ideal (𝓞 K)) (hq : q.IsMaximal) : (∏ p ∈ S, p) ≤ q ↔ q ∈ S := by
  constructor
  · intro h
    obtain ⟨p, hp, hpq⟩ := (Ideal.IsPrime.prod_le hq.isPrime).mp h
    rwa [← (hS p hp).eq_of_le hq.ne_top hpq]
  · intro h
    exact (Ideal.IsPrime.prod_le hq.isPrime).mpr ⟨q, h, le_rfl⟩

private theorem prod_ne_bot (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    (∏ p ∈ S, p) ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot]
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  rw [Ideal.zero_eq_bot]
  exact ne_bot_of_is_maximal p (hS p hp)

private theorem index_powers_local_le {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSn : ∀ p : Ideal (𝓞 K), p.IsMaximal → (n : 𝓞 K) ∈ p → p ∈ S)
    (hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K) (k : ℕ)
    (hk : ∀ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k) :
    (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := by
  calc (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index
      ≤ ∏ p ∈ S, (nthPowerSubgroup K n ⊔ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p k).index := index_global_congruence_le_prod_local n S hS k
    _ ≤ ∏ p ∈ S, n ^ 2 * Ideal.absNorm p ^ RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p :=
        Finset.prod_le_prod fun p hp => (local_power_congruence_index_le hn hζ p (hS p hp) k (hk p hp)).2
    _ = n ^ (2 * (S.card + nrComplexPlaces K)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, prod_absNorm_pow_valuation_eq n hn.ne' S hS hSn,
          hrank, ← pow_mul, ← pow_add, mul_add]

theorem exists_kummer_realization_avoiding {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (c : HeckeCharacter K)
    (hc : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I c.modulus → c.toFun I ^ n = 1)
    (ideals : Finset (Ideal (𝓞 K)))
    (hIdealConditions : ∀ q ∈ ideals, q.IsMaximal ∧ (n : 𝓞 K) ∉ q ∧ ¬ c.modulus ≤ q) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L),
      (∀ a b : Gal(L/K), a * b = b * a) ∧ ∃ (ψ : Gal(L/K) →* ℂˣ) (a : Ideal (𝓞 K)), a ≠ ⊥ ∧
        (∀ q ∈ ideals, ¬ a ≤ q) ∧ ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
          ¬ RayNormReciprocity.isRamifiedPrime K L p ∧ c.toFun p = ψ (RayNormReciprocity.arithmeticFrobeniusOrOne K L p) := by
  classical
  have hnPos : 0 < n := by omega
  have hcx : ∀ v : InfinitePlace K, v.IsComplex := isComplex_of_primitiveRoot_three_le hn hζ
  have hemp : ∀ A : Finset {v : InfinitePlace K // v.IsReal}, A = ∅ := by
    intro A
    ext v
    exact iff_of_false (fun _ => not_isReal_iff_isComplex.mpr (hcx v.1) v.2)
      (Finset.notMem_empty v)
  have hr1 : nrRealPlaces K = 0 := by
    rw [nrRealPlaces, Fintype.card_eq_zero_iff]
    exact ⟨fun v => not_isReal_iff_isComplex.mpr (hcx v.1) v.2⟩
  have hrank : Module.finrank ℚ K = 2 * nrComplexPlaces K := by
    have := card_add_two_mul_card_eq_rank K
    omega
  obtain ⟨S, hSProp, hS2, hSn, hSAux, hClosed⟩ := exists_avoiding_set_with_ideal_reps c.modulus c.modulus_ne_bot n (by omega) ideals
    (fun q hq => ⟨(hIdealConditions q hq).2.1, (hIdealConditions q hq).2.2⟩)
  obtain ⟨k₁, hkOneDef⟩ : ∃ k₁, k₁ = 1 + 2 * ∑ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p :=
    ⟨_, rfl⟩
  have hk₁ : ∀ k, k₁ ≤ k → ∀ p ∈ S, 2 * RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p < k := by
    intro k hk p hp
    have := Finset.single_le_sum (f := fun p => RayNormReciprocity.NormIndex.primeMultiplicity K (Ideal.span {(n : 𝓞 K)}) p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hsub : ∀ k, k₁ ≤ k → (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).subgroupOf (RayNormReciprocity.NormIndex.sUnitSubgroup K S) =
      (nthPowerSubgroup K n).subgroupOf (RayNormReciprocity.NormIndex.sUnitSubgroup K S) := by
    intro k hk
    have hC := sUnit_inf_congruence_le_powers hn hζ S hSProp hClosed hSn k (hk₁ k hk)
    ext x
    simp only [Subgroup.mem_subgroupOf]
    exact ⟨fun h => hC (Subgroup.mem_inf.mpr ⟨x.2, h⟩), fun h => Subgroup.mem_sup_left h⟩
  have hSupIndexNeZero : ∀ k, k₁ ≤ k → (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≠ 0 := fun k hk =>
    power_congruence_index_ne_zero hnPos hζ S hSProp k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hSupIndexUpper : ∀ k, k₁ ≤ k →
      (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := fun k hk =>
    index_powers_local_le hnPos hζ S hSProp hSn hrank k (fun p hp => by have := hk₁ k hk p hp; omega)
  have hsplit : ∀ k, k₁ ≤ k → (kummerSubgroup K n S k).index *
      ((nthPowerSubgroup K n).subgroupOf (RayNormReciprocity.NormIndex.sUnitSubgroup K S)).index =
        (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index := by
    intro k hk
    rw [← hsub k hk]
    exact index_sup_mul_index_subgroupOf _ _
  have hfin : ((nthPowerSubgroup K n).subgroupOf (RayNormReciprocity.NormIndex.sUnitSubgroup K S)).index ≠ 0 := by
    intro h0
    have h := hsplit k₁ le_rfl
    rw [h0, mul_zero] at h
    exact hSupIndexNeZero k₁ le_rfl h.symm
  obtain ⟨F, hCardEq, hCover, hFProp⟩ := exists_many_independent_sUnits hn hζ S hSProp
  have hSubgroupIndexLower : n ^ (S.card + nrComplexPlaces K) ≤
      ((nthPowerSubgroup K n).subgroupOf (RayNormReciprocity.NormIndex.sUnitSubgroup K S)).index :=
    hCardEq.trans (card_le_index_of_distinct_cosets _ _ hfin F hCover hFProp)
  obtain ⟨G₀, hGZero3, hGZeroAux⟩ :=
    exists_finset_closure_index_eq (nthPowerSubgroup K n) (RayNormReciprocity.NormIndex.sUnitSubgroup K S) hfin
  obtain ⟨L, fL, hLProp, hFieldMap2, hExtension5, hExtensionAux⟩ := exists_kummer_extension hnPos hζ G₀
  obtain ⟨hab, hAbelianAux⟩ := kummer_abelian_exponent_dvd hnPos hζ hExtensionAux
  have hUnramifiedOutsideS : ∀ p : Ideal (𝓞 K), p.IsMaximal → p ∉ S → ¬ RayNormReciprocity.isRamifiedPrime K L p := by
    intro p hp hpS
    refine not_ramified_of_coprime_unit_generators hnPos hζ hExtensionAux p hp (fun h => hpS (hSn p hp h)) ?_
    intro u hu
    have := hGZero3 u hu
    simp only [RayNormReciprocity.NormIndex.sUnitSubgroup, Subgroup.mem_iInf] at this
    exact this p ⟨hp, hpS⟩
  have hGalCardLower : n ^ (S.card + nrComplexPlaces K) ≤ Nat.card Gal(L/K) := by
    rw [IsGalois.card_aut_eq_finrank]
    refine hSubgroupIndexLower.trans ?_
    rw [← hGZeroAux]
    exact card_quotient_nth_powers_le_finrank hnPos hζ hExtensionAux
  have hCharAtPrime : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p : Ideal (𝓞 K), p.IsMaximal →
      (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus ≤ p → p ∈ S := by
    intro χ p hp hle
    by_contra hpS
    exact hUnramifiedOutsideS p hp hpS (isRamified_of_modulus_le hab χ p hp hle)
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + ∑ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K c.modulus p +
      ∑ p ∈ S, ∑ χ ∈ Chebotarev.galoisCharacters K L, RayNormReciprocity.NormIndex.primeMultiplicity K (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus p :=
    ⟨_, rfl⟩
  have hKOneLe : k₁ ≤ k := by omega
  have hModulusFactorLeK : ∀ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K c.modulus p ≤ k := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => RayNormReciprocity.NormIndex.primeMultiplicity K c.modulus p)
      (fun _ _ => Nat.zero_le _) hp
    omega
  have hCharModulusBound : ∀ χ : Gal(L/K) →* ℂˣ, ∀ p ∈ S,
      RayNormReciprocity.NormIndex.primeMultiplicity K (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus p ≤ k := by
    intro χ p hp
    have hχ : χ ∈ Chebotarev.galoisCharacters K L := by simp [Chebotarev.galoisCharacters]
    have h1 := Finset.single_le_sum
      (f := fun χ => RayNormReciprocity.NormIndex.primeMultiplicity K (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus p)
      (fun _ _ => Nat.zero_le _) hχ
    have h2 := Finset.single_le_sum (f := fun p => ∑ χ ∈ Chebotarev.galoisCharacters K L,
      RayNormReciprocity.NormIndex.primeMultiplicity K (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).modulus p) (fun _ _ => Nat.zero_le _) hp
    omega
  obtain ⟨ρ, hρ, -⟩ := exists_multiplicative_ideal_quotient_map n S k hSProp hClosed
  have hIndexNeZero : (kummerSubgroup K n S k).index ≠ 0 := by
    intro h0
    have h := hsplit k hKOneLe
    rw [h0, zero_mul] at h
    exact hSupIndexNeZero k hKOneLe h.symm
  have hIndexUpper : (kummerSubgroup K n S k).index ≤ n ^ (S.card + nrComplexPlaces K) := by
    have h := hsplit k hKOneLe
    have h2 := hSupIndexUpper k hKOneLe
    have hpos : 0 < n ^ (S.card + nrComplexPlaces K) := pow_pos hnPos _
    have h3 : (kummerSubgroup K n S k).index * n ^ (S.card + nrComplexPlaces K) ≤
        n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
      calc (kummerSubgroup K n S k).index * n ^ (S.card + nrComplexPlaces K)
          ≤ (kummerSubgroup K n S k).index * ((nthPowerSubgroup K n).subgroupOf (RayNormReciprocity.NormIndex.sUnitSubgroup K S)).index :=
            Nat.mul_le_mul_left _ hSubgroupIndexLower
        _ = (nthPowerSubgroup K n ⊔ localCongruenceInter K S k).index := h
        _ ≤ n ^ (2 * (S.card + nrComplexPlaces K)) := h2
        _ = n ^ (S.card + nrComplexPlaces K) * n ^ (S.card + nrComplexPlaces K) := by
            rw [← pow_add, two_mul]
    exact Nat.le_of_mul_le_mul_right h3 hpos
  have : Finite (Kˣ ⧸ kummerSubgroup K n S k) := Nat.finite_of_card_ne_zero hIndexNeZero
  have hQuotientCardLeGal : Nat.card (Kˣ ⧸ kummerSubgroup K n S k) ≤ Nat.card Gal(L/K) := hIndexUpper.trans hGalCardLower
  obtain ⟨complement, hGenerator⟩ := heckeCharacter_apply_eq_of_coprime n S k hSProp hClosed c (hemp _) hS2 hModulusFactorLeK hc
  have hΘ : ∀ χ : Gal(L/K) →* ℂˣ, ∃ θ : Kˣ ⧸ kummerSubgroup K n S k →* ℂˣ,
      ∀ ρ' : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k, IsRayClassRepresentation K n S k ρ' → ∀ I : Ideal (𝓞 K), I ≠ ⊥ →
        AvoidsPrimes K S I → (θ (ρ' I) : ℂ) = (Chebotarev.realizingHeckeCharacter exists_character_of_extension χ).toFun I :=
    fun χ => heckeCharacter_apply_eq_of_coprime n S k hSProp hClosed _ (hemp _) (hCharAtPrime χ) (hCharModulusBound χ)
      (fun I hI hcop => realization_pow_eq_one hAbelianAux χ I hI hcop)
  choose Θ hΘ using hΘ
  have hpS : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ (∏ q ∈ S, q) ≤ p →
      p ∉ S ∧ AvoidsPrimes K S p ∧ p ≠ ⊥ := by
    intro p hp hpa
    have hnS : p ∉ S := fun h => hpa ((prod_le_iff_mem S hSProp p hp).mpr h)
    refine ⟨hnS, fun q hq hle => hnS ?_, ne_bot_of_is_maximal p hp⟩
    rwa [hp.eq_of_le (hSProp q hq).ne_top hle]
  have hinj : Function.Injective Θ := by
    intro χ χ' hχ
    refine character_ext_of_frobenius_eq hab χ χ' (∏ q ∈ S, q) (prod_ne_bot S hSProp) ?_
    intro p hp hpa hUnramified2
    obtain ⟨-, hpr, hpb⟩ := hpS p hp hpa
    apply Units.ext
    rw [← realization_eq_at_unramified hab χ p hp hUnramified2,
      ← realization_eq_at_unramified hab χ' p hp hUnramified2, ← hΘ χ ρ hρ p hpb hpr,
      ← hΘ χ' ρ hρ p hpb hpr, hχ]
  obtain ⟨ψ, hψ⟩ := surjective_of_injective_of_card_le hab Θ hinj hQuotientCardLeGal complement
  refine ⟨L, fL, hLProp, hFieldMap2, hExtension5, hab, ψ, ∏ q ∈ S, q, prod_ne_bot S hSProp, ?_, ?_⟩
  · intro q hq hle
    exact hSAux q hq ((prod_le_iff_mem S hSProp q (hIdealConditions q hq).1).mp hle)
  · intro p hp hpa
    obtain ⟨hnS, hpr, hpb⟩ := hpS p hp hpa
    have hUnramified2 := hUnramifiedOutsideS p hp hnS
    refine ⟨hUnramified2, ?_⟩
    rw [← hGenerator ρ hρ p hpb hpr, ← hψ, hΘ ψ ρ hρ p hpb hpr,
      realization_eq_at_unramified hab ψ p hp hUnramified2]

end

end Deduction2.ZetaDivisibility.CoverStatement
