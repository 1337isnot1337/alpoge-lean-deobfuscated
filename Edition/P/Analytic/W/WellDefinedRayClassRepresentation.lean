/- Reading edition
Shows that unit ratios arising from two principal-ideal rewritings of the same ideal lie
in the local unit subgroup at a prime, supporting a multiplicative ray class
representation map.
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
  obtain ⟨j, hjMem, hjNotMem2⟩ := SetLike.not_le_iff_exists.mp hJNotLe2
  obtain ⟨j', hjPrimeMem, hjNotMem⟩ := SetLike.not_le_iff_exists.mp hNotLe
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
  have hProdMem : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') hiMem
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp hProdMem
  have hProdMemPrime : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') hjPrimeMem
  obtain ⟨i', hiPrimeMem, hi'⟩ := Ideal.mem_span_singleton_mul.mp hProdMemPrime
  have hProdMemAux : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hiPrimeMem
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp hProdMemAux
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
  have hdMem2 : d ∉ q := by
    intro hdMem2
    have : j * j' ∈ q := by rw [hProdEq]; exact Ideal.mul_mem_left q c hdMem2
    rcases hq.mem_or_mem this with h | h
    · exact hjNotMem2 h
    · exact hjNotMem h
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
  refine ⟨d, j', hdMem2, hjNotMem, ?_, by simp⟩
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
    obtain ⟨J, a, b, ha, hb, hIndexJ, hSpanEq15, hsupp⟩ := hClassGroup I hI
    obtain ⟨u, hu⟩ := hUnitExists a b ha hb
    exact ⟨J, a, b, u, hIndexJ, ha, hsupp, hSpanEq15, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ kummerSubgroup K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := kummerSubgroup K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have hRep : IsRayClassRepresentation K n S k ρ := by
    intro I J a b u hI hIndexJ ha hsupp hSpanEq15 hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, hSpec13, hSupp, hUnit⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := nthPowerSubgroup K n ⊔ localCongruenceInter K S k)
    rw [RayNormReciprocity.NormIndex.sUnitSubgroup, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hPrime, hMem⟩
    exact unit_ratio_mem_local_subgroup q hPrime.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => hMem (hSpec13 q hPrime h)) (fun h => hMem (hsupp q hPrime h)) hSupp hSpanEq15 hUnit hu
  refine ⟨ρ, hRep, ?_⟩
  intro I J hI hIndexJ
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, hRel, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', hJTwo, ha', hs₂, hRelPrime, hu'⟩ := rep J hIndexJ
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact hIndexJ h
  have hProdNeBot : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact hJTwo h
  have hsupp : SupportedOnPrimes K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have hSpanEq15 : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [hRel, hRelPrime]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have hUnitMul : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [hRep (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ hProdNeBot (mul_ne_zero ha ha') hsupp hSpanEq15
    hUnitMul, hRep I J₁ a b u hI hJ₁ ha hs₁ hRel hu, hRep J J₂ a' b' u' hIndexJ hJTwo ha' hs₂ hRelPrime hu',
    QuotientGroup.mk_mul]

end

end Deduction2.ZetaDivisibility.CoverStatement
