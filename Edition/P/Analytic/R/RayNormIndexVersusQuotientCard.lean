/- Reading edition
Bounds the index of the ray norm subgroup joined with S-units by the cardinality of the
ray norm quotient, using prime factorization, prime-to-S parts and supported ideal
representatives.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.P.PrimeToSupportRayClassMap
import P.Analytic.N.NormValuationInertiaCriterion
import P.Analytic.L.LocalCongruenceAndPositivity
import P.Analytic.R.RayNormClassQuotientMonoid
import P.Analytic.P.PositivityOfRayClassCount
import P.Analytic.N.NormPositivityAtComplexifiedPlaces
import P.Analytic.P.PrimesAboveRelativeNormDivisors
import P.Analytic.I.InertiaDegreeDividesNormValuation

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

open NumberField NumberField.InfinitePlace

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma mem_localCongruence_zero_of_coprime_rep (q : Ideal (𝓞 K)) (hq : q.IsPrime) (a : Kˣ) (X Y : 𝓞 K)
    (hY : Y ≠ 0) (haMulY : (a : K) * (Y : K) = (X : K)) (A₁ B₁ : Ideal (𝓞 K))
    (hAB : Ideal.span {X} * A₁ = Ideal.span {Y} * B₁) (hA : ¬ A₁ ≤ q) (hB : ¬ B₁ ≤ q) :
    a ∈ localCongruenceSubgroup K q 0 := by
  obtain ⟨t, htA, hTNotMem⟩ := Set.not_subset.mp hA
  have hXAux6 : X * t ∈ Ideal.span {Y} := by
    have : X * t ∈ Ideal.span {X} * A₁ := Ideal.mul_mem_mul (Ideal.mem_span_singleton_self X) htA
    rw [hAB] at this
    exact Ideal.mul_le_left this
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hXAux6
  have hSpanYMulEq : Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {Y} * (Ideal.span {t} * B₁) := by
    calc Ideal.span {Y} * (Ideal.span {u} * A₁) = Ideal.span {u * Y} * A₁ := by
          rw [← Ideal.span_singleton_mul_span_singleton, ← mul_assoc, mul_comm (Ideal.span {Y})]
      _ = Ideal.span {X * t} * A₁ := by rw [hu]
      _ = Ideal.span {t} * (Ideal.span {X} * A₁) := by
          rw [← Ideal.span_singleton_mul_span_singleton, mul_comm (Ideal.span {X}), mul_assoc]
      _ = Ideal.span {Y} * (Ideal.span {t} * B₁) := by rw [hAB, mul_left_comm]
  have hY' : Ideal.span {Y} ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]; exact hY
  have hcan := mul_left_cancel₀ hY' hSpanYMulEq
  have hUMem8 : u ∉ q := by
    intro hUMem8
    have h1 : Ideal.span {t} * B₁ ≤ q := by
      rw [← hcan]
      exact Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem q).mpr hUMem8)
    rcases (hq.mul_le).mp h1 with h | h
    · exact hTNotMem ((Ideal.span_singleton_le_iff_mem q).mp h)
    · exact hB h
  rw [mem_localCongruence_iff q 0 a]
  refine ⟨u, t, hUMem8, hTNotMem, ?_, by simp⟩
  have hYCastNeZero2 : (Y : K) ≠ 0 := by exact_mod_cast hY
  have hu' : (u : K) * (Y : K) = (X : K) * (t : K) := by
    exact_mod_cast congrArg (fun z : 𝓞 K => (z : K)) hu
  apply mul_right_cancel₀ hYCastNeZero2
  rw [hu', ← haMulY]
  ring

private lemma count_prod_primes_ne_eq_zero (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (s : Multiset (Ideal (𝓞 K))) (hs : ∀ P ∈ s, Prime P ∧ P ≠ v.asIdeal) :
    FractionalIdeal.count K v ((s.prod : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [FractionalIdeal.coeIdeal_top, FractionalIdeal.count_one]
  | cons P s ih =>
    have hP := hs P (Multiset.mem_cons_self P s)
    have ih' := ih (fun Q hQ => hs Q (Multiset.mem_cons_of_mem hQ))
    have hs0 : s.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 => ?_
      exact (hs 0 (Multiset.mem_cons_of_mem h0)).1.ne_zero rfl
    rw [Multiset.prod_cons, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.count_mul K v (FractionalIdeal.coeIdeal_ne_zero.mpr hP.1.ne_zero)
        (FractionalIdeal.coeIdeal_ne_zero.mpr hs0), ih', add_zero]
    let w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
      ⟨P, Ideal.isPrime_of_prime hP.1, hP.1.ne_zero⟩
    have hw : w ≠ v := fun h => hP.2 (by rw [← h])
    exact FractionalIdeal.count_maximal_coprime K v hw

private lemma eq_primeToPart_mul_sPart (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    I = primeToPart2 S I *
      (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod := by
  classical
  unfold primeToPart2
  rw [← Multiset.prod_add]
  conv_rhs => rw [Multiset.filter_add_not]
  exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm

private lemma mem_of_sPart_le_prime (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) (q : Ideal (𝓞 K))
    (hq : q.IsPrime)
    (h : (Multiset.filter (fun J => ¬ J ∉ S) (UniqueFactorizationMonoid.normalizedFactors I)).prod ≤ q) :
    q ∈ S := by
  classical
  obtain ⟨J, hJMem, hJLe⟩ := (hq.multiset_prod_le).mp h
  rw [Multiset.mem_filter] at hJMem
  have hJPrime : Prime J := UniqueFactorizationMonoid.prime_of_normalized_factor J hJMem.1
  have hJMaximal : J.IsMaximal := (Ideal.isPrime_of_prime hJPrime).isMaximal hJPrime.ne_zero
  rw [← hJMaximal.eq_of_le hq.ne_top hJLe]
  exact not_not.mp hJMem.2

private lemma le_pow_factor_multiplicity (m p : Ideal (𝓞 K)) (hm : m ≠ ⊥) : m ≤ p ^ primeMultiplicity K m p := by
  classical
  apply Ideal.le_of_dvd
  have h1 : Multiset.replicate (primeMultiplicity K m p) p ≤ UniqueFactorizationMonoid.normalizedFactors m := by
    rw [← Multiset.le_count_iff_replicate_le]
    unfold primeMultiplicity
    exact le_of_eq (by congr)
  have h2 := Multiset.prod_dvd_prod_of_le h1
  rw [Multiset.prod_replicate] at h2
  exact h2.trans (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hm)).dvd

omit [NumberField K] in
private lemma ideal_product_rearrange (alphaCore betaFactor Rx residual2 sα sβ n1 m1 nAlpha nBeta alphaFactor commonFactor nB mB : Ideal (𝓞 K))
    (hrel : sα * alphaFactor * alphaCore = sβ * commonFactor * betaFactor) (h1 : n1 * alphaFactor = m1 * nB) (h2 : nAlpha * commonFactor = nBeta * mB) :
    alphaCore * Rx * sα * m1 * nAlpha * (residual2 * nB) * (alphaFactor * commonFactor) =
      betaFactor * residual2 * sβ * n1 * nBeta * (Rx * mB) * (alphaFactor * commonFactor) := by
  calc alphaCore * Rx * sα * m1 * nAlpha * (residual2 * nB) * (alphaFactor * commonFactor)
        = (sα * alphaFactor * alphaCore) * (nAlpha * commonFactor) * (Rx * residual2 * m1 * nB) := by ring
    _ = (sβ * commonFactor * betaFactor) * (nBeta * mB) * (Rx * residual2 * m1 * nB) := by rw [hrel, h2]
    _ = (m1 * nB) * (sβ * commonFactor * betaFactor * nBeta * mB * Rx * residual2) := by ring
    _ = (n1 * alphaFactor) * (sβ * commonFactor * betaFactor * nBeta * mB * Rx * residual2) := by rw [h1]
    _ = betaFactor * residual2 * sβ * n1 * nBeta * (Rx * mB) * (alphaFactor * commonFactor) := by ring

theorem index_rayNorm_sup_sUnit_le_card (m : Ideal (𝓞 K)) (hm : m ≠ ⊥) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ p ∈ T, p.IsMaximal ∧ ¬ m ≤ p) (hM : HasSupportedIdealRepresentatives M fun Q => Q.under (𝓞 K) ∈ T) :
    (rayNormSubgroup K M (T ∪ primeSupport K m) (primeMultiplicity K m) ⊔ sUnitSubgroup K (T ∪ primeSupport K m)).index ≤
      rayNormQuotientCard K M m := by
  classical
  have hS : primeSupport K m ⊆ T ∪ primeSupport K m := Finset.subset_union_right
  obtain ⟨Φ, hΦ⟩ := exists_principal_rayClass_hom (M := M) m hm (T ∪ primeSupport K m) hS
  have hpos := rayNormQuotientCard_pos (M := M) m hm
  have hfin : Finite (ResidueRing.RayNormQuotient K M m) := by
    apply Nat.finite_of_card_ne_zero
    rw [ResidueRing.card_rayNormQuotient_eq_index]
    exact hpos.ne'
  have hKerIndexLe : Φ.ker.index ≤ rayNormQuotientCard K M m := by
    rw [Subgroup.index_ker, ← ResidueRing.card_rayNormQuotient_eq_index]
    calc Nat.card Φ.range ≤ Nat.card (ResidueRing.RayNormQuotient K M m)ˣ := Subgroup.card_le_card_group _
      _ ≤ Nat.card (ResidueRing.RayNormQuotient K M m) :=
        Nat.card_le_card_of_injective _ Units.val_injective
  have hKerIndexPos : 0 < Φ.ker.index := by
    rw [Subgroup.index_ker]
    exact Nat.card_pos
  suffices hKerLeSup : Φ.ker ≤ rayNormSubgroup K M (T ∪ primeSupport K m) (primeMultiplicity K m) ⊔ sUnitSubgroup K (T ∪ primeSupport K m) from
    (Nat.le_of_dvd hKerIndexPos (Subgroup.index_dvd_of_le hKerLeSup)).trans hKerIndexLe
  intro a ha
  rw [MonoidHom.mem_ker] at ha
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (𝓞 K) (a : K)
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hYCastNeZero : (y : K) ≠ 0 := by exact_mod_cast hy0
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_div] at hxy
    exact a.ne_zero hxy.symm
  have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
  have haK : (a : K) = (x : K) / (y : K) := hxy.symm
  have haQuotient : a = Units.mk0 (x : K) hxK * (Units.mk0 (y : K) hYCastNeZero)⁻¹ := by
    ext
    simp [haK, div_eq_mul_inv]
  have hPhiEq6 : Φ (Units.mk0 (x : K) hxK) = Φ (Units.mk0 (y : K) hYCastNeZero) := by
    rw [haQuotient, map_mul, map_inv, mul_inv_eq_one] at ha
    exact ha
  have hUnitsValEq := congrArg Units.val hPhiEq6
  rw [hΦ _ x hx0 rfl, hΦ _ y hy0 rfl, ResidueRing.rayClassMk_mul] at hUnitsValEq
  obtain ⟨α, β, A, B, hα, hβ, hA, hB, -, -, hrel⟩ := hUnitsValEq
  obtain ⟨idealA, a₁, b₁, ha₁, hb₁, hIdealA, hAEq, hARel⟩ := hM A hA
  obtain ⟨JB, a₂, b₂, ha₂, hb₂, hJB, hBEq, hBRel⟩ := hM B hB
  have hNormEqIntNormCast : ∀ b : 𝓞 M, Algebra.norm K (b : M) = ((Algebra.intNorm (𝓞 K) (𝓞 M) b : 𝓞 K) : K) :=
    fun b => (Algebra.algebraMap_intNorm (L := M) b).symm
  have hIntNormNeZero : ∀ b : 𝓞 M, b ≠ 0 → Algebra.intNorm (𝓞 K) (𝓞 M) b ≠ 0 :=
    fun b hb => Algebra.intNorm_ne_zero.mpr hb
  have hSpanMulCompat : ∀ (c d : 𝓞 M) (I J : Ideal (𝓞 M)), Ideal.span {c} * I = Ideal.span {d} * J →
      Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) c} * Ideal.relNorm (𝓞 K) I =
        Ideal.span {Algebra.intNorm (𝓞 K) (𝓞 M) d} * Ideal.relNorm (𝓞 K) J := by
    intro c d I J h
    rw [← Ideal.relNorm_singleton, ← Ideal.relNorm_singleton, ← map_mul, ← map_mul, h]
  have hN1 := hSpanMulCompat a₁ b₁ A idealA hAEq
  have hN2 := hSpanMulCompat a₂ b₂ B JB hBEq
  have hx' : Ideal.span {x} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hy' : Ideal.span {y} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hxs := eq_primeToPart_mul_sPart (T ∪ primeSupport K m) _ hx'
  have hYFactorization := eq_primeToPart_mul_sPart (T ∪ primeSupport K m) _ hy'
  obtain ⟨Rx, hRxEq⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ primeSupport K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {x}))).prod := ⟨_, rfl⟩
  obtain ⟨residual2, hRyEq⟩ : ∃ R, R = (Multiset.filter (fun J => ¬ J ∉ T ∪ primeSupport K m)
      (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {y}))).prod := ⟨_, rfl⟩
  rw [← hRxEq] at hxs
  rw [← hRyEq] at hYFactorization
  have hRxSupport : ∀ q : Ideal (𝓞 K), q.IsPrime → Rx ≤ q → q ∈ T ∪ primeSupport K m :=
    fun q hq h => mem_of_sPart_le_prime _ _ q hq (hRxEq ▸ h)
  have hRySupport : ∀ q : Ideal (𝓞 K), q.IsPrime → residual2 ≤ q → q ∈ T ∪ primeSupport K m :=
    fun q hq h => mem_of_sPart_le_prime _ _ q hq (hRyEq ▸ h)
  have hRelNormMulNe : Ideal.relNorm (𝓞 K) A * Ideal.relNorm (𝓞 K) B ≠ 0 :=
    mul_ne_zero ((Ideal.relNorm_eq_bot_iff).not.mpr hA) ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
  have hXY : Ideal.span {x * α * Algebra.intNorm (𝓞 K) (𝓞 M) b₁ * Algebra.intNorm (𝓞 K) (𝓞 M) a₂} *
      (residual2 * Ideal.relNorm (𝓞 K) idealA) =
      Ideal.span {y * β * Algebra.intNorm (𝓞 K) (𝓞 M) a₁ * Algebra.intNorm (𝓞 K) (𝓞 M) b₂} *
      (Rx * Ideal.relNorm (𝓞 K) JB) := by
    apply mul_right_cancel₀ hRelNormMulNe
    simp only [← Ideal.span_singleton_mul_span_singleton]
    rw [hxs, hYFactorization]
    exact ideal_product_rearrange _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrel hN1 hN2
  have hAlphaCastNeZero : (α : K) ≠ 0 := by exact_mod_cast hα.1
  have hBetaCastNeZero : (β : K) ≠ 0 := by exact_mod_cast hβ.1
  have hCastNeZero : ∀ c : 𝓞 M, c ≠ 0 → (c : M) ≠ 0 := fun c hc => by exact_mod_cast hc
  let y₀ : Mˣ := Units.mk0 (((b₁ : M) * (a₂ : M)) / ((a₁ : M) * (b₂ : M)))
    (div_ne_zero (mul_ne_zero (hCastNeZero _ hb₁) (hCastNeZero _ ha₂)) (mul_ne_zero (hCastNeZero _ ha₁) (hCastNeZero _ hb₂)))
  let n : Kˣ := Units.map (Algebra.norm K : M →* K) y₀
  have hy₀ : ((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M)) = (b₁ : M) * (a₂ : M) := by
    simp only [y₀, Units.val_mk0]
    field_simp [hCastNeZero _ ha₁, hCastNeZero _ hb₂]
  have hn : (n : K) * (((Algebra.intNorm (𝓞 K) (𝓞 M) a₁ : 𝓞 K) : K) *
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₂ : 𝓞 K) : K)) =
      ((Algebra.intNorm (𝓞 K) (𝓞 M) b₁ : 𝓞 K) : K) * ((Algebra.intNorm (𝓞 K) (𝓞 M) a₂ : 𝓞 K) : K) := by
    rw [← hNormEqIntNormCast, ← hNormEqIntNormCast, ← hNormEqIntNormCast, ← hNormEqIntNormCast]
    calc (n : K) * (Algebra.norm K (a₁ : M) * Algebra.norm K (b₂ : M))
        = Algebra.norm K (((y₀ : Mˣ) : M) * ((a₁ : M) * (b₂ : M))) := by
          rw [map_mul, map_mul]; rfl
      _ = Algebra.norm K ((b₁ : M) * (a₂ : M)) := by rw [hy₀]
      _ = Algebra.norm K (b₁ : M) * Algebra.norm K (a₂ : M) := map_mul _ _ _
  have hn_mem : n ∈ normSubgroup K M := ⟨y₀, rfl⟩
  let w : Kˣ := Units.mk0 (β : K) hBetaCastNeZero * (Units.mk0 (α : K) hAlphaCastNeZero)⁻¹ * n⁻¹
  have hUnitFactorization : a = w * (a * w⁻¹) := by rw [mul_comm a w⁻¹, mul_inv_cancel_left]
  rw [hUnitFactorization]
  refine Subgroup.mul_mem_sup ?_ ?_
  · rw [rayNormSubgroup, Subgroup.mem_inf]
    constructor
    · rw [mem_positiveAtPlaces_iff]
      intro v hV
      have h1 := hα.2.2 v hV
      have h2 := hβ.2.2 v hV
      have h3 : 0 < embedding_of_isReal v.2 (n : K) := norm_pos_at_complexified_place v hV _ y₀.ne_zero
      simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_inv₀]
      exact mul_pos (mul_pos h2 (inv_pos.mpr h1)) (inv_pos.mpr h3)
    · rw [Subgroup.mem_iInf]
      intro p
      rw [Subgroup.mem_iInf]
      intro hpS
      refine Subgroup.mul_mem _ ?_ (le_sup_right (a := localCongruenceSubgroup K p (primeMultiplicity K m p))
        (Subgroup.inv_mem _ hn_mem))
      by_cases hMax7 : p ∈ primeSupport K m
      · refine le_sup_left (b := normSubgroup K M) ?_
        have hPMemFactors : p ∈ UniqueFactorizationMonoid.normalizedFactors m := Multiset.mem_toFinset.mp hMax7
        have hpP : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hPMemFactors
        have hpI : p.IsPrime := Ideal.isPrime_of_prime hpP
        have hmp : m ≤ p := Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hPMemFactors)
        have hMPRelation := le_pow_factor_multiplicity m p hm
        have hnot : ∀ c : 𝓞 K, c - 1 ∈ m → c ∉ p := by
          intro c hc hcp
          apply hpI.ne_top
          rw [Ideal.eq_top_iff_one]
          have := p.sub_mem hcp (hmp hc)
          rwa [sub_sub_cancel] at this
        rw [mem_localCongruence_iff p (primeMultiplicity K m p)]
        refine ⟨β, α, hnot β hβ.2.1, hnot α hα.2.1, ?_, ?_⟩
        · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
          field_simp
        · apply hMPRelation
          have := m.sub_mem hβ.2.1 hα.2.1
          rwa [sub_sub_sub_cancel_right] at this
      · have hpT : p ∈ T := by
          rcases Finset.mem_union.mp hpS with h | h
          · exact h
          · exact absurd h hMax7
        have hFactorCountZero : primeMultiplicity K m p = 0 :=
          Multiset.count_eq_zero.mpr (fun h => hMax7 (Multiset.mem_toFinset.mpr h))
        rw [hFactorCountZero]
        have hPPrime := (hT p hpT).1
        let v : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
          ⟨p, hPPrime.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hPPrime (RingOfIntegers.not_isField K)⟩
        refine (mem_units_sup_norm_iff_inertia_dvd (M := M) v _).mpr ?_
        have hSpanSingletonRelation : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K))
            ((Units.mk0 (β : K) hBetaCastNeZero * (Units.mk0 (α : K) hAlphaCastNeZero)⁻¹ : Kˣ) : K) =
            FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) *
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α))⁻¹ := by
          rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.spanSingleton_mul_spanSingleton]
          simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        have hsα : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr hAlphaCastNeZero
        have hSpanBetaNeZero : FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β) ≠ 0 :=
          FractionalIdeal.spanSingleton_ne_zero_iff.mpr hBetaCastNeZero
        rw [hSpanSingletonRelation, FractionalIdeal.count_mul K v hSpanBetaNeZero (inv_ne_zero hsα), FractionalIdeal.count_inv]
        have hf := congrArg (fun I : Ideal (𝓞 K) => (I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)) hrel
        simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton] at hf
        have hRelNormANeZero : ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hA)
        have hRelNormBNeZero : ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr ((Ideal.relNorm_eq_bot_iff).not.mpr hB)
        have hcx : ((primeToPart2 (T ∪ primeSupport K m) (Ideal.span {x}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (primeToPart_ne_bot_coprime m hm _ hS _ hx').1
        have hSpanYPartCast : ((primeToPart2 (T ∪ primeSupport K m) (Ideal.span {y}) : Ideal (𝓞 K)) :
            FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
          FractionalIdeal.coeIdeal_ne_zero.mpr (primeToPart_ne_bot_coprime m hm _ hS _ hy').1
        have hc := congrArg (FractionalIdeal.count K v) hf
        rw [FractionalIdeal.count_mul K v (mul_ne_zero hsα hRelNormANeZero) hcx,
          FractionalIdeal.count_mul K v hsα hRelNormANeZero,
          FractionalIdeal.count_mul K v (mul_ne_zero hSpanBetaNeZero hRelNormBNeZero) hSpanYPartCast,
          FractionalIdeal.count_mul K v hSpanBetaNeZero hRelNormBNeZero] at hc
        have hIdealCount : ∀ I : Ideal (𝓞 K), FractionalIdeal.count K v
            ((primeToPart2 (T ∪ primeSupport K m) I : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) = 0 := by
          intro I
          apply count_prod_primes_ne_eq_zero
          intro P hP
          rw [Multiset.mem_filter] at hP
          refine ⟨UniqueFactorizationMonoid.prime_of_normalized_factor P hP.1, ?_⟩
          rintro rfl
          exact hP.2 hpS
        rw [hIdealCount, hIdealCount] at hc
        have hCountA := inertiaDeg_dvd_count_relNorm (M := M) v A hA
        have hCountB := inertiaDeg_dvd_count_relNorm (M := M) v B hB
        have heq : FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K β)) +
            -FractionalIdeal.count K v
              (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (algebraMap (𝓞 K) K α)) =
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) A : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) -
            FractionalIdeal.count K v
              ((Ideal.relNorm (𝓞 K) B : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
          linarith
        rw [heq]
        exact dvd_sub hCountA hCountB
  · rw [sUnitSubgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hQMax, hQCondition⟩
    refine mem_localCongruence_zero_of_coprime_rep q hQMax.isPrime _ _ _ ?_ ?_ _ _ hXY ?_ ?_
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hy0 hβ.1) (hIntNormNeZero _ ha₁)) (hIntNormNeZero _ hb₂)
    · have hwK : ((a * w⁻¹ : Kˣ) : K) = (x : K) * (α : K) * (n : K) / ((y : K) * (β : K)) := by
        simp only [w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, haK]
        field_simp
      rw [hwK, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hYCastNeZero hBetaCastNeZero)]
      push_cast
      linear_combination ((x : K) * (α : K) * (y : K) * (β : K)) * hn
    · intro h
      rcases (hQMax.isPrime.mul_le).mp h with h | h
      · exact hQCondition (hRySupport q hQMax.isPrime h)
      · obtain ⟨Q, hQ, hLe20, hQq⟩ := exists_maximal_over_of_relNorm_le idealA hIdealA q hQMax.isPrime h
        exact hQCondition (Finset.mem_union_left _ (hQq ▸ hARel Q hQ hLe20))
    · intro h
      rcases (hQMax.isPrime.mul_le).mp h with h | h
      · exact hQCondition (hRxSupport q hQMax.isPrime h)
      · obtain ⟨Q, hQ, hLe20, hQq⟩ := exists_maximal_over_of_relNorm_le JB hJB q hQMax.isPrime h
        exact hQCondition (Finset.mem_union_left _ (hQq ▸ hBRel Q hQ hLe20))

end NormIndex

end RayNormReciprocity

end Deduction2
