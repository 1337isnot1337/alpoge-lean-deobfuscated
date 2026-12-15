/- Reading edition
Proves that for a cyclic extension the odd Tate cohomology of S-units under the Galois
generator is trivial, by expressing norm-one S-units as quotients y/σ(y) when S contains
ramified primes.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.G.GaloisStableUnitsAndNorms
import P.Analytic.A.AdicCountsAndLocalUnitSubgroup
import P.Analytic.G.GaloisInvarianceOfValuationCounts
import P.Analytic.V.ValuationCountUnderUnramifiedLift
import P.Analytic.U.UnitMatchingIdealOutsideSet

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain

private def toHeightOne {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩

private lemma count_span_singleton_mul {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb

private lemma restrictedUnits_pow_apply (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (unitsCongruentAwayFrom K M S)) :
    (((((restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) ^ i) z).toMul :
      unitsCongruentAwayFrom K M S) : Mˣ) = galoisUnitsMap K M (σ ^ i) ((z.toMul : unitsCongruentAwayFrom K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [galoisUnitsMap]
  | succ i ih =>
    rw [pow_succ']
    change galoisUnitsMap K M σ ((((restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S)
      (galoisUnits_mem_sUnits S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [galoisUnitsMap, pow_succ', AlgEquiv.mul_apply]

private lemma normSumEnd_restrictedUnits_apply (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (unitsCongruentAwayFrom K M S)) :
    ((((normSumEnd (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) n)
      z).toMul : unitsCongruentAwayFrom K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, galoisUnitsMap K M (σ ^ i) ((z.toMul : unitsCongruentAwayFrom K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S)
      (galoisUnits_mem_sUnits S σ)) ^ i) z = ∑ i ∈ s, ((restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S)
      (galoisUnits_mem_sUnits S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [normSumEnd, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [restrictedUnits_pow_apply]

private lemma prod_galois_pow_eq_norm (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have hOrderSigmaEqFinrank : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← hOrderSigmaEqFinrank, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]

private lemma count_unit_eq_zero_outside (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ unitsCongruentAwayFrom K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ localCongruenceSubgroup M Q.asIdeal 0 := by
    simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (mem_localCongruenceSubgroup_zero_iff Q u).1 h

private lemma exists_quotient_of_norm_one (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : HasSupportedIdealRepresentatives K (· ∈ S))
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ unitsCongruentAwayFrom K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), galoisUnitsMap K M (σ ^ i) x = 1) :
    ∃ y ∈ unitsCongruentAwayFrom K M S, y / galoisUnitsMap K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, galoisUnitsMap, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [prod_galois_pow_eq_norm σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : galoisUnitsMap K M (σ ^ k) x ∈ unitsCongruentAwayFrom K M S := galoisUnits_mem_sUnits S (σ ^ k) x hx
      have h0 := count_unit_eq_zero_outside S Q hQ _ hxk
      simp only [galoisUnitsMap, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, count_span_singleton_mul Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have hSameUnder : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := exists_galois_conj_of_same_under2 Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [count_spanSingleton_galois_eq (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have hCEventuallyZero : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c hCEventuallyZero
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases hBZero2 : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, hBZero2, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := exists_unit_matching_counts_outside S hK b hBZero2
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let mappedUnit : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have hSigmaFixesMap : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / mappedUnit, ?_, ?_⟩
  · simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf]
    rintro Q ⟨hQPrime, hQCondition⟩
    have hUnderMaximal : (Q.under (𝓞 K)).IsMaximal := by
      haveI := hQPrime
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := toHeightOne Q hQPrime
    let p := toHeightOne (Q.under (𝓞 K)) hUnderMaximal
    refine (mem_localCongruenceSubgroup_zero_iff v (y / mappedUnit)).2 ?_
    have e1 : (y : M) = ((y / mappedUnit : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [mappedUnit, Units.val_div_eq_div_val, htne]
    have h1 := count_span_singleton_mul v ((y / mappedUnit : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := count_spanSingleton_unramified_eq p v rfl (fun h => hQCondition (hUnramified2 _ hUnderMaximal h)) (t : K)
    have h3 := ht p hQCondition
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from hQCondition)]
      exact hSameUnder v hex.choose hex.choose_spec.symm hQCondition
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, galoisUnitsMap, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      mappedUnit, Units.val_mk0, hSigmaFixesMap]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp

theorem card_oddTate_sUnits_eq_one (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : HasSupportedIdealRepresentatives K (· ∈ S))
    (hUnramified2 : ∀ p : Ideal (𝓞 K), p.IsMaximal → isRamifiedPrime K M p → p ∈ S) :
    Nat.card (oddTateCohomology (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (normSumEnd (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ))
      (Module.finrank K M)).ker ≤
      (1 - restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        galoisUnitsMap K M (σ ^ i) ((z.toMul : unitsCongruentAwayFrom K M S) : Mˣ) = 1 := by
      have h0 : (normSumEnd (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S) (galoisUnits_mem_sUnits S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← normSumEnd_restrictedUnits_apply, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := exists_quotient_of_norm_one σ hσ S hK hUnramified2 _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (oddTateCohomology (restrictedUnitsEnd (galoisUnitsMap K M σ) (unitsCongruentAwayFrom K M S)
      (galoisUnits_mem_sUnits S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
