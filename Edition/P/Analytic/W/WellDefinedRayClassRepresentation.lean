/- Reading edition
P.M04071 · Does every finite prime set generating the class group admit a ray class representation?

In project-zeros, let n, k : ℕ, let S : Finset (Ideal (𝓞 K)) satisfy hS : ∀ p ∈ S, p.IsMaximal
(carried in the signature and not invoked inside the proof), and assume
HasSupportedIdealRepresentatives K (· ∈ S) (P.M51919, line 39). The main theorem
exists_multiplicative_ideal_quotient_map (w482423, source lines 87–151) produces a map
ρ : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k (P.M63431, lines 20–21) satisfying
IsRayClassRepresentation K n S k ρ (P.M63431, lines 29–33) and ρ (I · J) = ρ I · ρ J for all
nonzero ideals I, J ≠ ⊥. Well-definedness uses only the sUnitSubgroup K S summand of
kummerSubgroup; neither n nor k plays a role in the proof, and the constructed ρ sends ⊥ to 1.

1. Comparing two presentations at a prime q (unit_ratio_mem_local_subgroup, w319204, source lines
   17–85). Omits [NumberField K] (line 16) and assumes only q.IsPrime (not maximality), I ≠ ⊥,
   a, a' ≠ 0, ¬ J ≤ q, ¬ J' ≤ q, (a) · I = (b) · J, (a') · I = (b') · J', (u : K) · a = b, and
   (u' : K) · a' = b' (no J ≠ ⊥ or J' ≠ ⊥ hypothesis is needed here). Pick j ∈ J \ q and
   j' ∈ J' \ q, deduce b, b' ≠ 0 from I ≠ ⊥ and a, a' ≠ 0 (lines 23–36), and solve inside the two
   ideal equalities for i, i' ∈ I, c ∈ J', and d ∈ J with b j = a i, a' i = b' c, b' j' = a' i',
   and a i' = b d (lines 37–48). Then b a' j = a b' c and a b' j' = b a' d; multiplying and
   cancelling a b a' b' ≠ 0 gives j j' = c d, so primality of q forces d ∉ q (lines 49–70). In K,
   cancelling a a' ≠ 0 from a b' j' = b a' d yields u' j' = u d, hence (u⁻¹ u') · j' = d with
   d, j' ∉ q and d − j' ∈ q^0 = ⊤, placing u⁻¹ u' in localCongruenceSubgroup K q 0 (lines 71–85).
2. Choice-based definition of ρ (source lines 92–106). For each I ≠ ⊥, unpack
   HasSupportedIdealRepresentatives to get (J, a, b) with a, b ≠ 0, J ≠ ⊥, SupportedOnPrimes K S J,
   and (a) · I = (b) · J, and attach u = b / a ∈ Kˣ. Define ρ I as the coset of the chosen u when
   I ≠ ⊥, and 1 when I = ⊥.
3. Independence of representative (source lines 107–119). Given any presentation (J, a, b, u) of
   I ≠ ⊥ with J ≠ ⊥, a ≠ 0, and SupportedOnPrimes K S J, compare it with the chosen tuple
   (J₀, a₀, b₀, u₀). For every maximal q ∉ S, neither J₀ nor J lies in q, so step 1 puts u₀⁻¹ u
   in localCongruenceSubgroup K q 0. Intersecting over all maximal q ∉ S places u₀⁻¹ u in
   sUnitSubgroup K S ≤ kummerSubgroup K n S k.
4. Multiplicativity on nonzero ideals (source lines 120–151). Given I, J ≠ ⊥ with presentations
   (J₁, a, b, u) and (J₂, a', b', u'), form (J₁ · J₂, a a', b b', u u'). Check I · J ≠ ⊥,
   J₁ · J₂ ≠ ⊥, SupportedOnPrimes K S (J₁ · J₂) (using primality of maximal ideals),
   (a a') · (I · J) = (b b') · (J₁ · J₂), and (u u') · (a a') = b b', then apply step 3 three
   times to get ρ (I · J) = u u' = ρ I · ρ J.

Sanity check: for K = ℚ, S = {(2)}, and I = (3), compare (1)(3) = (3)(1) (a = 1, b = 3, J = (1),
u = 3) with (2)(3) = (3)(2) (a' = 2, b' = 3, J' = (2), u' = 3/2). At q = (3), picking j = 1 ∈ J
and j' = 2 ∈ J' gives i = 3, c = 2, i' = 3, d = 1, with j j' = 2 = c d, d = 1 ∉ (3), and
(u⁻¹ u') · j' = (1/2) · 2 = 1 = d; indeed u⁻¹ u' = 1/2 lies in sUnitSubgroup ℚ {(2)}.

Used by P.M16968.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.K.KummerTheoryDefinitions

namespace Deduction2.ZetaDivisibility.CoverStatement

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma unit_ratio_mem_local_subgroup (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (hJNotLe2 : ¬ J ≤ q)
    (hNotLe : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ RayNormReciprocity.NormIndex.localCongruenceSubgroup K q 0 := by
  obtain ⟨j, hjMem, hjNotMemQ⟩ := SetLike.not_le_iff_exists.mp hJNotLe2
  obtain ⟨j', hjPrimeMem, hjPrimeNotMemQ⟩ := SetLike.not_le_iff_exists.mp hNotLe
  have hb : b ≠ 0 := by
    rintro rfl
    have : Ideal.span {a} * I = ⊥ := by rw [h1, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have hb' : b' ≠ 0 := by
    rintro rfl
    have : Ideal.span {a'} * I = ⊥ := by rw [h2, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha' (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have m1 : b * j ∈ Ideal.span {a} * I := by
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) hjMem
  obtain ⟨i, hiMem, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have haPrimeIMem : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') hiMem
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp haPrimeIMem
  have hbPrimeJPrimeMem : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') hjPrimeMem
  obtain ⟨i', hiPrimeMem, hi'⟩ := Ideal.mem_span_singleton_mul.mp hbPrimeJPrimeMem
  have haIPrimeMem : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hiPrimeMem
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp haIPrimeMem
  have e1 : b * a' * j = a * b' * c := by
    calc b * a' * j = a' * (b * j) := by ring
      _ = a' * (a * i) := by rw [hi]
      _ = a * (a' * i) := by ring
      _ = a * b' * c := by rw [← hc]; ring
  have e2 : a * b' * j' = b * a' * d := by
    calc a * b' * j' = a * (b' * j') := by ring
      _ = a * (a' * i') := by rw [hi']
      _ = a' * (a * i') := by ring
      _ = b * a' * d := by rw [← hd]; ring
  have hProdNe : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have hProdEq : j * j' = c * d := by
    apply mul_left_cancel₀ hProdNe
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have hdNotMemQ : d ∉ q := by
    intro hdMemQ
    have : j * j' ∈ q := by rw [hProdEq]; exact Ideal.mul_mem_left q c hdMemQ
    rcases hq.mem_or_mem this with h | h
    · exact hjNotMemQ h
    · exact hjPrimeNotMemQ h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have haPrimeNe : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 haPrimeNe)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', hdNotMemQ, hjPrimeNotMemQ, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem exists_multiplicative_ideal_quotient_map (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (hClassGroup : RayNormReciprocity.NormIndex.HasSupportedIdealRepresentatives K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k, IsRayClassRepresentation K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have hUnitExists : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ SupportedOnPrimes K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, hJNeBot, hSpanMulEq, hsupp⟩ := hClassGroup I hI
    obtain ⟨u, hu⟩ := hUnitExists a b ha hb
    exact ⟨J, a, b, u, hJNeBot, ha, hsupp, hSpanMulEq, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := kummerSubgroup K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have hRep : IsRayClassRepresentation K n S k ρ := by
    intro I J a b u hI hJNeBot ha hsupp hSpanMulEq hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, hJ0Supported, hSpanEq0, hUnit⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := nthPowerSubgroup K n ⊔ localCongruenceInter K S k)
    rw [RayNormReciprocity.NormIndex.sUnitSubgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hqMax, hqNotMemS⟩
    exact unit_ratio_mem_local_subgroup q hqMax.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => hqNotMemS (hJ0Supported q hqMax h)) (fun h => hqNotMemS (hsupp q hqMax h)) hSpanEq0 hSpanMulEq hUnit hu
  refine ⟨ρ, hRep, ?_⟩
  intro I J hI hJNeBot
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, hRel, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', hJ2NeBot, ha', hs₂, hRelPrime, hu'⟩ := rep J hJNeBot
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact hJNeBot h
  have hProdNeBot : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact hJ2NeBot h
  have hsupp : SupportedOnPrimes K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have hSpanMulEq : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [hRel, hRelPrime]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have hUnitMul : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [hRep (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ hProdNeBot (mul_ne_zero ha ha') hsupp hSpanMulEq
    hUnitMul, hRep I J₁ a b u hI hJ₁ ha hs₁ hRel hu, hRep J J₂ a' b' u' hJNeBot hJ2NeBot ha' hs₂ hRelPrime hu',
    QuotientGroup.mk_mul]

end

end Deduction2.ZetaDivisibility.CoverStatement
