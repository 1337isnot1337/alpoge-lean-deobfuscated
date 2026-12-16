/- Reading edition
P.M86045 · When does a Hecke character factor through a Kummer quotient?

In project-zeros, let n, k : ℕ, let S : Finset (Ideal (𝓞 K)) consist of maximal ideals (hS), and
assume HasSupportedIdealRepresentatives K (· ∈ S) (P.M51919, line 39). Let d : HeckeCharacter K
(P.M33870, line 18) satisfy: (i) d.realSignPlaces = ∅ (so d((a)) = 1 whenever a ≠ 0 and
a − 1 ∈ d.modulus, with no sign factor at real places), (ii) every maximal p with d.modulus ≤ p
lies in S (hsupp), (iii) primeMultiplicity K d.modulus p ≤ k for every p ∈ S (hk; P.M51919, line
43), and (iv) d.toFun I ^ n = 1 for every nonzero ideal I coprime to d.modulus (hd). No positivity
hypothesis is placed on n or k, nor nonemptiness on S: n = 0 makes hd trivial (since z^0 = 1) and
gives (Kˣ)⁰ = {1}, k = 0 forces d.modulus = ⊤ via hsupp and hk, and S = ∅ is handled explicitly. The main theorem
heckeCharacter_apply_eq_of_coprime (w736489, source lines 117–359) produces a single homomorphism
θ : Kˣ ⧸ kummerSubgroup K n S k →* ℂˣ (independent of ρ) such that for every ρ with
IsRayClassRepresentation K n S k ρ (P.M63431, lines 29–33) and every I ≠ ⊥ with AvoidsPrimes K S I,
(θ (ρ I) : ℂ) = d.toFun I.

1. Factor-count helpers (source lines 24–110, section Aux). Every normalized factor of I ≠ ⊥ is
   maximal and contains I (isMaximal_and_le_of_mem_factors, w441010, lines 24–28); primes not
   containing I have count 0 (count_factors_eq_zero_of_not_le, w386039, lines 30–34); nonzero
   ideals with equal counts at all maximal ideals are equal (eq_of_count_factors_eq, w325596,
   lines 36–46). Filtering normalizedFactors I by · ∈ S splits any I ≠ ⊥ as A · B with
   SupportedOnPrimes K S A and AvoidsPrimes K S B (exists_factor_supported_mul_coprime, w378073,
   lines 48–72), and count_avoiding_part (w651495, lines 78–87, using ne_bot_of_mul_ne_bot,
   w516661, lines 75–76) gives count q B = 0 if q ∈ S and count q I otherwise. Then
   mem_modulus_of_mem_pow_all (w027494, lines 89–110) shows that for m ≠ ⊥ supported on S with
   multiplicities ≤ k, having z ∈ p^k for all p ∈ S implies z ∈ m (handling z = 0 directly and
   comparing factor counts otherwise).
2. Unit character and n-th powers (source lines 125–173). P.M01691's exists_unit_character_of_hecke
   yields δ : Kˣ →* ℂˣ. Record integral-fraction representations v = r · s⁻¹ (lines 137–153) and
   splittings (x) = A · B with δ x = d.toFun B for nonzero x : 𝓞 K (lines 154–160). To show
   kummerSubgroup K n S k ≤ δ.ker (lines 161–333), first check nthPowerSubgroup K n (lines
   163–173): each nonzero x gives δ x ^ n = d.toFun B ^ n = 1 by hd, so δ (v^n) = 1.
3. Local congruences and S-units (source lines 174–333). For γ ∈ localCongruenceInter K S k
   (lines 174–295), P.M45720's mem_localCongruence_iff (w306059, line 17) gives xf p, yf p ∈ 𝓞 K \ p
   with γ · yf p = xf p and xf p − yf p ∈ p^k. If S = ∅ take any fraction γ = w / s; otherwise
   D := span {yf p | p ∈ S} is coprime to each p ∈ S, hence to ∏ p ∈ S, p, yielding s ∈ D outside
   every p ∈ S (so s ≠ 0) and w = s · γ ∈ 𝓞 K (lines 184–226). From w · yf p = s · xf p, we get
   w ∉ p and w − s ∈ p^k for all p ∈ S, so w − s ∈ d.modulus by mem_modulus_of_mem_pow_all (lines
   227–254). Pick a ≠ 0 with s · a − 1 ∈ d.modulus (if the Bezout coefficient is 0, then
   1 ∈ d.modulus and a = 1 works, lines 255–267); then w · a − 1 ∈ d.modulus too. Using d.map_span
   and d.realSignPlaces = ∅, d((w)) · d((a)) = 1 = d((s)) · d((a)), so d((w)) = d((s)) and δ γ = 1
   (lines 268–295). For u ∈ sUnitSubgroup K S (lines 296–333), write u = r / s and split
   (r) = Ar · Br, (s) = As · Bs; at every maximal q ∉ S, writing u = x / y with x, y ∉ q gives
   r · y = s · x, so Br and Bs have equal factor counts at all maximal ideals, whence Br = Bs and
   δ u = 1.
4. Quotient lift and matching ρ (source lines 334–359). Set θ := QuotientGroup.lift _ δ hKerLe.
   For any ray class representation ρ and I ≠ ⊥ avoiding S, pick J ≠ ⊥ supported on S and
   a, b ≠ 0 with (a) · I = (b) · J, put u = b / a, and split (a) = Aa · Ba, (b) = Ab · Bb. Then
   θ (ρ I) = δ u = d.toFun Bb · (d.toFun Ba)⁻¹. Matching maximal-ideal counts inside and outside S
   gives Ba · I = Bb, and cancelling d.toFun Ba ≠ 0 yields d.toFun I.

Sanity check: take K = ℚ, n = 2, S = {(5)}, k = 1, and d((m)) = (|m|/5) (Legendre symbol mod 5,
d.modulus = (5), d.realSignPlaces = ∅ since (−1/5) = 1 so a ≡ 1 mod 5 gives (|a|/5) = 1 for both
signs of a). For I = (3), using (2)(3) = (6)(1) (a = 2, b = 6, J = (1), u = 3) gives Ba = (2),
Bb = (6), Ba · I = Bb, and θ(3) = d((6)) / d((2)) = 1 / (−1) = −1 = d((3)); using (5)(3) = (3)(5)
(u = 3/5) gives Ba = (1), Bb = (3), and θ(3/5) = (−1) / 1 = −1.

Used by P.M16968.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions
import P.Analytic.U.UnitCharacterFromHeckeCharacter
import P.Analytic.L.LocalCongruenceAndPositivity

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

section Aux

open scoped Classical

open UniqueFactorizationMonoid

variable {K : Type} [Field K] [NumberField K]

private lemma isMaximal_and_le_of_mem_factors (I q : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hq : q ∈ normalizedFactors I) : q.IsMaximal ∧ I ≤ q := by
  have hqNotBot : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
  rw [Ideal.mem_normalizedFactors_iff hI] at hq
  exact ⟨hq.1.isMaximal hqNotBot, hq.2⟩

private lemma count_factors_eq_zero_of_not_le (I q : Ideal (𝓞 K)) (h : ¬ I ≤ q) :
    Multiset.count q (normalizedFactors I) = 0 := by
  by_cases hI : I = ⊥
  · exact absurd (hI ▸ bot_le) h
  exact Multiset.count_eq_zero.mpr fun hq => h (isMaximal_and_le_of_mem_factors I q hI hq).2

private lemma eq_of_count_factors_eq (X Y : Ideal (𝓞 K)) (hX : X ≠ ⊥) (hY : Y ≠ ⊥)
    (h : ∀ q : Ideal (𝓞 K), q.IsMaximal →
      Multiset.count q (normalizedFactors X) = Multiset.count q (normalizedFactors Y)) :
    X = Y := by
  have hFactorsEq : normalizedFactors X = normalizedFactors Y := by
    ext q
    by_cases hq : q.IsMaximal
    · exact h q hq
    · rw [Multiset.count_eq_zero.mpr (fun hm => hq (isMaximal_and_le_of_mem_factors X q hX hm).1),
        Multiset.count_eq_zero.mpr (fun hm => hq (isMaximal_and_le_of_mem_factors Y q hY hm).1)]
  rw [← Ideal.prod_normalizedFactors_eq_self hX, ← Ideal.prod_normalizedFactors_eq_self hY, hFactorsEq]

private lemma exists_factor_supported_mul_coprime (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal)
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    ∃ A B : Ideal (𝓞 K), I = A * B ∧ SupportedOnPrimes K S A ∧ AvoidsPrimes K S B := by
  have key : ∀ N : Multiset (Ideal (𝓞 K)), N ≤ normalizedFactors I → ∀ Q : Ideal (𝓞 K),
      Q.IsMaximal → N.prod ≤ Q → ∃ a ∈ N, a = Q := by
    intro N hN Q hQ hle
    have hIN : I ≤ N.prod := by
      apply Ideal.le_of_dvd
      calc N.prod ∣ (normalizedFactors I).prod := Multiset.prod_dvd_prod_of_le hN
        _ = I := Ideal.prod_normalizedFactors_eq_self hI
    have hQNeBot : Q ≠ ⊥ := fun h => hI (le_bot_iff.mp (h ▸ hIN.trans hle))
    have hpr : Prime Q := Ideal.prime_of_isPrime hQNeBot hQ.isPrime
    obtain ⟨a, ha, hQa⟩ := hpr.exists_mem_multiset_dvd (Ideal.dvd_iff_le.mpr hle)
    refine ⟨a, ha, ?_⟩
    exact (isMaximal_and_le_of_mem_factors I a hI (Multiset.mem_of_le hN ha)).1.eq_of_le hQ.ne_top
      (Ideal.le_of_dvd hQa)
  refine ⟨((normalizedFactors I).filter (· ∈ S)).prod,
    ((normalizedFactors I).filter (fun a => ¬ a ∈ S)).prod, ?_, ?_, ?_⟩
  · rw [Multiset.prod_filter_mul_prod_filter_not, Ideal.prod_normalizedFactors_eq_self hI]
  · intro Q hQ hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) Q hQ hle
    exact (Multiset.mem_filter.mp ha).2
  · intro p hp hle
    obtain ⟨a, ha, rfl⟩ := key _ (Multiset.filter_le _ _) p (hS p hp) hle
    exact (Multiset.mem_filter.mp ha).2 hp

omit [NumberField K] in
private lemma ne_bot_of_mul_ne_bot (A B : Ideal (𝓞 K)) (h : A * B ≠ ⊥) : A ≠ ⊥ ∧ B ≠ ⊥ := by
  constructor <;> rintro rfl <;> simp at h

private lemma count_avoiding_part (S : Finset (Ideal (𝓞 K))) (I A B : Ideal (𝓞 K)) (hI : I ≠ ⊥)
    (hIFactor : I = A * B) (hA : SupportedOnPrimes K S A) (hB : AvoidsPrimes K S B) (q : Ideal (𝓞 K))
    (hq : q.IsMaximal) :
    Multiset.count q (normalizedFactors B) =
      if q ∈ S then 0 else Multiset.count q (normalizedFactors I) := by
  obtain ⟨hANotBot, hB0⟩ := ne_bot_of_mul_ne_bot A B (hIFactor ▸ hI)
  split_ifs with hqMemS
  · exact count_factors_eq_zero_of_not_le B q (hB q hqMemS)
  · rw [hIFactor, normalizedFactors_mul hANotBot hB0, Multiset.count_add,
      count_factors_eq_zero_of_not_le A q (fun h => hqMemS (hA q hq h)), zero_add]

private lemma mem_modulus_of_mem_pow_all (S : Finset (Ideal (𝓞 K))) (k : ℕ) (m : Ideal (𝓞 K))
    (hm : m ≠ ⊥) (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → m ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K m p ≤ k) (z : 𝓞 K) (hz : ∀ p ∈ S, z ∈ p ^ k) :
    z ∈ m := by
  by_cases hZero : z = 0
  · rw [hZero]; exact m.zero_mem
  have hs0 : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.span_singleton_le_iff_mem, ← Ideal.dvd_iff_le,
    dvd_iff_normalizedFactors_le_normalizedFactors hm hs0, Multiset.le_iff_count]
  intro q
  by_cases hq : q ∈ normalizedFactors m
  · obtain ⟨hqm, hmLeQ⟩ := isMaximal_and_le_of_mem_factors m q hm hq
    have hqMemS := hsupp q hqm hmLeQ
    have hirr : Irreducible q := (prime_of_normalized_factor q hq).irreducible
    have hqNotBot : q ≠ ⊥ := (prime_of_normalized_factor q hq).ne_zero
    have hdvd : q ^ k ∣ Ideal.span {z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hz q hqMemS))
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k hqNotBot) hs0).mp hdvd
    have hc := Multiset.count_le_of_le q hle
    rw [normalizedFactors_of_irreducible_pow hirr, normalize_eq, Multiset.count_replicate_self] at hc
    exact (hk q hqMemS).trans hc
  · rw [Multiset.count_eq_zero.mpr hq]; exact Nat.zero_le _

end Aux


variable {K : Type} [Field K] [NumberField K]

theorem heckeCharacter_apply_eq_of_coprime (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (hSupported11 : RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S)) (d : HeckeCharacter K) (hSupportEmpty : d.realSignPlaces = ∅)
    (hsupp : ∀ p : Ideal (𝓞 K), p.IsMaximal → d.modulus ≤ p → p ∈ S)
    (hk : ∀ p ∈ S, RayNormReciprocity.NormIndex.primeMultiplicity K d.modulus p ≤ k)
    (hd : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → IsCoprime I d.modulus → d.toFun I ^ n = 1) :
    ∃ θ : Kˣ ⧸ kummerSubgroup K n S k →* ℂˣ, ∀ ρ : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k,
      IsRayClassRepresentation K n S k ρ → ∀ I : Ideal (𝓞 K), I ≠ ⊥ → AvoidsPrimes K S I → (θ (ρ I) : ℂ) = d.toFun I := by
  classical
  obtain ⟨δ, hδ⟩ := exists_unit_character_of_hecke d S hS hsupp
  have hcop : ∀ B : Ideal (𝓞 K), AvoidsPrimes K S B → IsCoprime B d.modulus := by
    intro B hB
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra h
    obtain ⟨Q, hQ, hle⟩ := Ideal.exists_le_maximal _ h
    exact hB Q (hsupp Q hQ (le_sup_right.trans hle)) (le_sup_left.trans hle)
  have hCoeNeZero : ∀ x : 𝓞 K, x ≠ 0 → (x : K) ≠ 0 := fun x hx => RingOfIntegers.coe_ne_zero_iff.mpr hx
  have hSpanNeBot : ∀ x : 𝓞 K, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have hSpanAvoids : ∀ x : 𝓞 K, (∀ p ∈ S, x ∉ p) → AvoidsPrimes K S (Ideal.span {x}) :=
    fun x hx p hp h => hx p hp ((Ideal.span_singleton_le_iff_mem _).mp h)
  have hFracRep : ∀ v : Kˣ, ∃ r s : 𝓞 K, ∃ (hr : r ≠ 0) (hs : s ≠ 0),
      v = Units.mk0 (r : K) (hCoeNeZero r hr) * (Units.mk0 (s : K) (hCoeNeZero s hs))⁻¹ ∧
        (v : K) * (s : K) = (r : K) := by
    intro v
    obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (v : K)
    have hs : (s : 𝓞 K) ≠ 0 := nonZeroDivisors.coe_ne_zero s
    have hr : r ≠ 0 := by
      rintro rfl
      rw [map_zero, mul_eq_zero] at h
      rcases h with h | h
      · exact v.ne_zero h
      · exact hs (RingOfIntegers.coe_eq_zero_iff.mp h)
    refine ⟨r, s, hr, hs, ?_, h⟩
    ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    rw [eq_mul_inv_iff_mul_eq₀ (hCoeNeZero _ hs)]
    exact h
  have hIdealRep : ∀ (x : 𝓞 K) (hx : x ≠ 0), ∃ B : Ideal (𝓞 K), AvoidsPrimes K S B ∧ B ≠ ⊥ ∧
      (∃ A, Ideal.span {x} = A * B ∧ SupportedOnPrimes K S A) ∧
        (δ (Units.mk0 (x : K) (hCoeNeZero x hx)) : ℂ) = d.toFun B := by
    intro x hx
    obtain ⟨A, B, hAB, hA, hB⟩ := exists_factor_supported_mul_coprime S hS _ (hSpanNeBot x hx)
    exact ⟨B, hB, (ne_bot_of_mul_ne_bot A B (hAB ▸ hSpanNeBot x hx)).2, ⟨A, hAB, hA⟩,
      hδ x _ A B rfl hAB hA hB⟩
  have hKerLe : kummerSubgroup K n S k ≤ δ.ker := by
    refine sup_le (sup_le ?_ ?_) ?_
    · rintro u ⟨v, rfl⟩
      rw [MonoidHom.mem_ker]
      have hPowOne : ∀ (x : 𝓞 K) (hx : x ≠ 0), δ (Units.mk0 (x : K) (hCoeNeZero x hx)) ^ n = 1 := by
        intro x hx
        obtain ⟨B, hB, hB0, -, hvx⟩ := hIdealRep x hx
        ext
        rw [Units.val_pow_eq_pow_val, hvx, Units.val_one]
        exact hd B hB0 (hcop B hB)
      obtain ⟨r, s, hr, hs, hvFracEq, -⟩ := hFracRep v
      rw [powMonoidHom_apply, map_pow, hvFracEq, map_mul, map_inv, mul_pow, inv_pow, hPowOne r hr,
        hPowOne s hs, inv_one, mul_one]
    · intro γ hγ
      rw [MonoidHom.mem_ker]
      have hLocalRep : ∀ p ∈ S, ∃ x y : 𝓞 K, x ∉ p ∧ y ∉ p ∧ (γ : K) * (y : K) = (x : K) ∧
          x - y ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        unfold localCongruenceInter at hγ
        rw [Subgroup.mem_iInf] at hγ
        exact (RayNormReciprocity.NormIndex.mem_localCongruence_iff p k γ).mp (Subgroup.mem_iInf.mp (hγ p) hp)
      choose! xf yf hxf hyf hGammaMulYf hxyfDiffMem using hLocalRep
      obtain ⟨s, hs0, hsS, w, hw⟩ : ∃ s : 𝓞 K, s ≠ 0 ∧ (∀ p ∈ S, s ∉ p) ∧
          ∃ w : 𝓞 K, (s : K) * (γ : K) = (w : K) := by
        by_cases hSEmpty : S = ∅
        · obtain ⟨r, s, hr, hs, -, hrs⟩ := hFracRep γ
          exact ⟨s, hs, by simp [hSEmpty], r, by rw [mul_comm]; exact hrs⟩
        · let D : Ideal (𝓞 K) := Ideal.span {t | ∃ p ∈ S, t = yf p}
          have hD : ∀ t ∈ D, ∃ w : 𝓞 K, (t : K) * (γ : K) = (w : K) := by
            intro t ht
            induction ht using Submodule.span_induction with
            | mem t ht =>
              obtain ⟨p, hp, rfl⟩ := ht
              exact ⟨xf p, by rw [mul_comm]; exact hGammaMulYf p hp⟩
            | zero => exact ⟨0, by simp⟩
            | add a b _ _ ha hb =>
              obtain ⟨wA, hwa⟩ := ha
              obtain ⟨wB, hwb⟩ := hb
              refine ⟨wA + wB, ?_⟩
              rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_add,
                map_add, add_mul]
              exact congrArg₂ (· + ·) hwa hwb
            | smul c a _ ha =>
              obtain ⟨wA, hwa⟩ := ha
              refine ⟨c * wA, ?_⟩
              rw [smul_eq_mul, RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap,
                map_mul, map_mul, mul_assoc]
              exact congrArg _ hwa
          have hCoprime : ∀ p ∈ S, IsCoprime D p := by
            intro p hp
            rw [Ideal.isCoprime_iff_sup_eq]
            by_contra h
            have heq := (hS p hp).eq_of_le h le_sup_right
            have hmem : yf p ∈ D ⊔ p := Ideal.mem_sup_left (Ideal.subset_span ⟨p, hp, rfl⟩)
            rw [← heq] at hmem
            exact hyf p hp hmem
          have hcp : IsCoprime D (∏ p ∈ S, p) := IsCoprime.prod_right hCoprime
          rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hcp
          obtain ⟨s, hsMem, t, ht, hst⟩ := hcp
          have hsS : ∀ p ∈ S, s ∉ p := by
            intro p hp hsInP
            have htp : t ∈ p := Ideal.le_of_dvd (Finset.dvd_prod_of_mem _ hp) ht
            exact (hS p hp).ne_top ((Ideal.eq_top_iff_one _).mpr (hst ▸ p.add_mem hsInP htp))
          obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hSEmpty
          exact ⟨s, fun h => hsS p0 hp0 (h ▸ p0.zero_mem), hsS, hD s hsMem⟩
      have hr0 : w ≠ 0 := by
        rintro rfl
        have h0 : ((0 : 𝓞 K) : K) = 0 := map_zero _
        rw [h0, mul_eq_zero] at hw
        exact hw.elim (hCoeNeZero s hs0) γ.ne_zero
      have hwy : ∀ p ∈ S, w * yf p = s * xf p := by
        intro p hp
        have h1 := hGammaMulYf p hp
        apply RingOfIntegers.coe_injective
        rw [map_mul, map_mul]
        linear_combination (-((yf p : 𝓞 K) : K)) * hw + (s : K) * h1
      have hrS : ∀ p ∈ S, w ∉ p := by
        intro p hp hwp
        have := (hS p hp).isPrime
        have h2 : s * xf p ∈ p := hwy p hp ▸ p.mul_mem_right _ hwp
        rcases Ideal.IsPrime.mem_or_mem ‹_› h2 with h | h
        exacts [hsS p hp h, hxf p hp h]
      have hDiffMemAllPow : ∀ p ∈ S, w - s ∈ p ^ k := by
        intro p hp
        have := (hS p hp).isPrime
        have h1 : (w - s) * yf p ∈ p ^ k := by
          have e : (w - s) * yf p = s * (xf p - yf p) := by
            rw [sub_mul, hwy p hp]; ring
          rw [e]; exact Ideal.mul_mem_left _ _ (hxyfDiffMem p hp)
        rcases Ideal.IsPrime.mem_pow_mul p h1 with h | h
        exacts [h, absurd h (hyf p hp)]
      have hDiffMem : w - s ∈ d.modulus :=
        mem_modulus_of_mem_pow_all S k d.modulus d.modulus_ne_bot hsupp hk _ hDiffMemAllPow
      obtain ⟨a, ha0, ha⟩ : ∃ a : 𝓞 K, a ≠ 0 ∧ s * a - 1 ∈ d.modulus := by
        have hc := hcop _ (hSpanAvoids s hsS)
        rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one, Submodule.mem_sup] at hc
        obtain ⟨y1, hy1, y2, hy2, hy⟩ := hc
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hy1
        have hsa : s * a - 1 ∈ d.modulus := by
          have e : s * a - 1 = -y2 := by linear_combination hy
          rw [e]; exact d.modulus.neg_mem hy2
        by_cases ha0 : a = 0
        · refine ⟨1, one_ne_zero, ?_⟩
          have h1 : (1 : 𝓞 K) ∈ d.modulus := by simpa [ha0] using d.modulus.neg_mem hsa
          rw [(Ideal.eq_top_iff_one _).mpr h1]; exact Submodule.mem_top
        · exact ⟨a, ha0, hsa⟩
      have hCharMulOne : ∀ x : 𝓞 K, x ≠ 0 → x * a - 1 ∈ d.modulus →
          d.toFun (Ideal.span {x}) * d.toFun (Ideal.span {a}) = 1 := by
        intro x hx hxa
        rw [← d.map_mul, Ideal.span_singleton_mul_span_singleton,
          d.map_span _ (mul_ne_zero hx ha0) hxa, hSupportEmpty, Finset.prod_empty]
      have hwa : w * a - 1 ∈ d.modulus := by
        have e : w * a - 1 = (w - s) * a + (s * a - 1) := by ring
        rw [e]; exact d.modulus.add_mem (d.modulus.mul_mem_right _ hDiffMem) ha
      have h1 := hCharMulOne w hr0 hwa
      have h2 := hCharMulOne s hs0 ha
      have hda : d.toFun (Ideal.span {a}) ≠ 0 := fun h => by
        rw [h, mul_zero] at h2; exact zero_ne_one h2
      have heq : d.toFun (Ideal.span {w}) = d.toFun (Ideal.span {s}) :=
        mul_right_cancel₀ hda (h1.trans h2.symm)
      have hCoprimeRep : ∀ (x : 𝓞 K) (hx : x ≠ 0), (∀ p ∈ S, x ∉ p) →
          (δ (Units.mk0 (x : K) (hCoeNeZero x hx)) : ℂ) = d.toFun (Ideal.span {x}) := by
        intro x hx hxS
        refine hδ x _ ⊤ _ rfl (by rw [Ideal.top_mul]) ?_ (hSpanAvoids x hxS)
        intro Q hQ hle
        exact (hQ.ne_top (top_le_iff.mp hle)).elim
      have hγ' : γ = Units.mk0 (w : K) (hCoeNeZero w hr0) * (Units.mk0 (s : K) (hCoeNeZero s hs0))⁻¹ := by
        ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
        rw [eq_mul_inv_iff_mul_eq₀ (hCoeNeZero s hs0), mul_comm]
        exact hw
      rw [hγ', map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [hCoprimeRep w hr0 hrS, hCoprimeRep s hs0 hsS, heq]
    · intro u hu
      rw [MonoidHom.mem_ker]
      obtain ⟨r, s, hr, hs, huFracEq, hrs⟩ := hFracRep u
      obtain ⟨Br, hBr, hBrNeBot, ⟨Ar, hSpanR, hAr⟩, hvr⟩ := hIdealRep r hr
      obtain ⟨Bs, hBs, hBsNeBot, ⟨As, hSpanS, hAs⟩, hvs⟩ := hIdealRep s hs
      have hB : Br = Bs := by
        apply eq_of_count_factors_eq Br Bs hBrNeBot hBsNeBot
        intro q hq
        rw [count_avoiding_part S _ Ar Br (hSpanNeBot r hr) hSpanR hAr hBr q hq,
          count_avoiding_part S _ As Bs (hSpanNeBot s hs) hSpanS hAs hBs q hq]
        split_ifs with hqMemS
        · rfl
        · have huMem : u ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K q 0 := by
            unfold RayNormReciprocity.NormIndex.sUnitSubgroup at hu
            rw [Subgroup.mem_iInf] at hu
            exact Subgroup.mem_iInf.mp (hu q) ⟨hq, hqMemS⟩
          have := hq.isPrime
          obtain ⟨x, y, hx, hy, hxy, -⟩ := (RayNormReciprocity.NormIndex.mem_localCongruence_iff q 0 u).mp huMem
          have hx0 : x ≠ 0 := fun h => hx (h ▸ q.zero_mem)
          have hy0 : y ≠ 0 := fun h => hy (h ▸ q.zero_mem)
          have hint : r * y = s * x := by
            apply RingOfIntegers.coe_injective
            rw [map_mul, map_mul]
            linear_combination (-(y : K)) * hrs + (s : K) * hxy
          have h := congrArg
            (fun z => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {z})))
            hint
          simp only [← Ideal.span_singleton_mul_span_singleton] at h
          rw [UniqueFactorizationMonoid.normalizedFactors_mul (hSpanNeBot r hr) (hSpanNeBot y hy0),
            UniqueFactorizationMonoid.normalizedFactors_mul (hSpanNeBot s hs) (hSpanNeBot x hx0),
            Multiset.count_add, Multiset.count_add,
            count_factors_eq_zero_of_not_le (Ideal.span {y}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            count_factors_eq_zero_of_not_le (Ideal.span {x}) q (by rwa [Ideal.span_singleton_le_iff_mem]),
            add_zero, add_zero] at h
          exact h
      rw [huFracEq, map_mul, map_inv, mul_inv_eq_one]
      ext
      rw [hvr, hvs, hB]
  refine ⟨QuotientGroup.lift _ δ hKerLe, ?_⟩
  intro ρ hρ I hI hIS
  obtain ⟨J, a, b, ha, hb, hJNeBot, hab, hJSupported⟩ := hSupported11 I hI
  have hu : ((Units.mk0 (b : K) (hCoeNeZero b hb) * (Units.mk0 (a : K) (hCoeNeZero a ha))⁻¹ : Kˣ) : K) *
      (a : K) = b := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    exact inv_mul_cancel_right₀ (hCoeNeZero a ha) _
  rw [hρ I J a b _ hI hJNeBot ha hJSupported hab hu, QuotientGroup.lift_mk, map_mul, map_inv]
  obtain ⟨Ba, hBa, hBaNeBot, ⟨Aa, hSpanA, hAa⟩, hva⟩ := hIdealRep a ha
  obtain ⟨Bb, hBb, hBbNeBot, ⟨Ab, hSpanB, hAb⟩, hvb⟩ := hIdealRep b hb
  have hBI : Ba * I = Bb := by
    apply eq_of_count_factors_eq _ _ (fun h => (Ideal.mul_eq_bot.mp h).elim hBaNeBot hI) hBbNeBot
    intro q hq
    rw [UniqueFactorizationMonoid.normalizedFactors_mul hBaNeBot hI, Multiset.count_add,
      count_avoiding_part S _ Aa Ba (hSpanNeBot a ha) hSpanA hAa hBa q hq,
      count_avoiding_part S _ Ab Bb (hSpanNeBot b hb) hSpanB hAb hBb q hq]
    split_ifs with hqMemS
    · rw [count_factors_eq_zero_of_not_le I q (hIS q hqMemS)]
    · have h := congrArg (fun X => Multiset.count q (UniqueFactorizationMonoid.normalizedFactors X)) hab
      rw [UniqueFactorizationMonoid.normalizedFactors_mul (hSpanNeBot a ha) hI,
        UniqueFactorizationMonoid.normalizedFactors_mul (hSpanNeBot b hb) hJNeBot, Multiset.count_add,
        Multiset.count_add, count_factors_eq_zero_of_not_le J q (fun h => hqMemS (hJSupported q hq h)), add_zero] at h
      exact h
  rw [Units.val_mul, Units.val_inv_eq_inv_val, hvb, hva, ← hBI, d.map_mul]
  have hda : d.toFun Ba ≠ 0 := fun h => ((d.eq_zero_iff Ba hBaNeBot).mp h) (hcop Ba hBa)
  rw [mul_comm (d.toFun Ba), mul_assoc, mul_inv_cancel₀ hda, mul_one]

end

end Deduction2.ZetaDivisibility.CoverStatement
