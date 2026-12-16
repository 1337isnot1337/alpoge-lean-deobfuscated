/- Reading edition
P.M82430 · Why does the lifted twisted von Mangoldt function equal the sum over Galois twists?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 10).
Combines `HeckeCharacter.twistedMangoldt` (`v471415`, `P.M58045`), `ChebyshevBounds.finite_primes_absNorm_le`
(`v481545.w919143`, `P.M85065`), and `Chebotarev.sum_characters_pow_eq` (`w636409.w214772`,
`P.M21965`, using `realizingHeckeCharacter` `w043416` and `galoisCharacters` `w203552` from
`P.M71685`).

Main theorem: `mangoldt_lift_eq_sum_twists` (`w621119`, source lines 109–238).
Assumes a Galois extension `K'/K` of number fields (16–17), `hr : galoisCharacterRealization`
(`w590000`, `P.M33870`, assumed rather than proved), `hab : ∀ a b : Gal(K'/K), a * b = b * a`, a
character `c` on `K` and its base change `c'` on `K'` satisfying `c'.toFun I = c.toFun (relNorm I)`
for all ideals `I`, twists `d χ` with `(d χ).toFun I = c.toFun I * (realizingHeckeCharacter hr χ).toFun I`,
a finset `T : Finset ℕ` covering all ramified maximal ideals of `𝓞 K` (`hT`, 114–115), and `n : ℕ`
with `hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n` (116). Proves
  c'.twistedMangoldt n = ∑ χ ∈ Chebotarev.galoisCharacters K K', (d χ).twistedMangoldt n.
Unused hypotheses: `T`, `hT`, and `hn` are carried in the signature but never referenced in the
proof body, because `Chebotarev.sum_characters_pow_eq` (line 143) holds at every finite prime `v`
and every `k ≥ 1`, including ramified primes (where `galoisCharacterRealization` sets the
realizing character to `0` whenever `χ` is nontrivial on inertia). At `n = 0` and `n = 1`, both
sides are `0` (`Finset.Icc 1 0 = ∅` and `1 < Ideal.absNorm v.asIdeal`).

1. Prime-norm, relative-norm and index helpers (21–107; write `N(v) := Ideal.absNorm v.asIdeal`,
   `f_v := v.asIdeal.inertiaDegIn (𝓞 K')`, and `c(I) := c.toFun I`).
   Proves `1 < N(v)` (`one_lt_absNorm_prime`, `w961997`, 21–29), `c(I^k) = c(I)^k` (`toFun_pow2`,
   `w094174`, 31–35), `0 < f_v` (`inertiaDegIn_pos`, `w698410`, 37–39), `N(w) = N(v)^f_v`
   (`abs_norm_eq_abs_norm_under_pow_inertia_deg`, `w127425`, 41–45), and `relNorm w = v^f_v`
   (`relNorm_eq_under_pow_inertiaDeg`, `w409898`, 47–55) for `w` lying over `v = w.under (𝓞 K)`.
   `sum_pow_divisible_reindex` (`w100283`, 57–91) reindexes `j ∈ [1, n]` with `a^j = n ∧ f ∣ j` to
   `k ∈ [1, n]` with `a^(f * k) = n` using `1 < a` and `0 < f`. `support_local_sum_subset_finite`
   (`w792520`, 93–107) restricts the `finsum` in `twistedMangoldt` to `{v | N(v) ≤ n}`.
2. Summing the twisted side (121–145).
   For each `v` with `N(v) ≤ n`, swaps `∑ χ` and `∑ k ∈ [1, n]`, pulls out `c(v)^k`, and applies
   `sum_characters_pow_eq` (using `hab` and `1 ≤ k`), leaving `g_v * f_v * c(v)^k * log N(v)` when
   `N(v)^k = n` and `f_v ∣ k`, where `g_v = (v.asIdeal.primesOver (𝓞 K')).ncard`.
3. Grouping the lifted side by fibers over `v` (146–228).
   Restricts `c'.twistedMangoldt n` to `{w | N(w) ≤ n}` and partitions by `w ↦ w.under (𝓞 K)`
   (152–159). Every `w` over `v` gives the same `k`-sum (161–178). When that sum is nonzero, some
   `k ≥ 1` has `N(v)^(f_v * k) = n`, so every prime `w` over `v` satisfies `N(w) = N(v)^f_v ≤ n`,
   hence the filtered fiber has cardinality `g_v` (196–228).
4. Matching the two sides (229–238).
   Swaps `∑ χ` and `∑ v` on the right and matches each `v`-term via `sum_pow_divisible_reindex`.

Small-case check: for a quadratic extension `K'/K` with `c` trivial (`c.toFun _ = 1`) and an
inert prime `v` of norm `q` (`f_v = 2`, `g_v = 1`), the two Galois characters `{1, χ}` give
`1^k + (-1)^k`, so the contribution of `v` (and the sole prime `w` above it) is `0` at `n = q`
(`k = 1`, matching `N(w) = q^2 > q`) and `2 * log q = log (q^2)` at `n = q^2` (`k = 2`).
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.P.PrimeIdealNormBounds
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.C.CharacterPowerSumsAtPrimes
import P.Analytic.R.RayNormQuotientsAndReciprocity

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

open IsDedekindDomain

private lemma one_lt_absNorm_prime {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    1 < Ideal.absNorm v.asIdeal := by
  have h0 : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  have h1 : Ideal.absNorm v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.isPrime.ne_top
  omega

private lemma toFun_pow2 {F : Type} [Field F] [NumberField F] (c : HeckeCharacter F) (I : Ideal (𝓞 F))
    (k : ℕ) : c.toFun (I ^ k) = c.toFun I ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ideal.one_eq_top, c.map_top]
  | succ k ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private lemma inertiaDegIn_pos (v : HeightOneSpectrum (𝓞 K)) :
    0 < v.asIdeal.inertiaDegIn (𝓞 K') :=
  Nat.pos_of_ne_zero (Ideal.inertiaDegIn_ne_zero Gal(K'/K))

private lemma abs_norm_eq_abs_norm_under_pow_inertia_deg (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K), Ideal.absNorm_pow_inertiaDeg]

private lemma relNorm_eq_under_pow_inertiaDeg (w : HeightOneSpectrum (𝓞 K')) :
    Ideal.relNorm (𝓞 K) w.asIdeal = (w.under (𝓞 K)).asIdeal ^
      (w.under (𝓞 K)).asIdeal.inertiaDegIn (𝓞 K') := by
  have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  have : (w.under (𝓞 K)).asIdeal.IsMaximal :=
    (w.under (𝓞 K)).isPrime.isMaximal (w.under (𝓞 K)).ne_bot
  rw [Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(K'/K),
    Ideal.relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal]

private lemma sum_pow_divisible_reindex (a f n : ℕ) (ha : 1 < a) (hf : 0 < f) (x : ℕ → ℂ) :
    (∑ j ∈ Finset.Icc 1 n, if a ^ j = n ∧ f ∣ j then x j else 0) =
      ∑ k ∈ Finset.Icc 1 n, if a ^ (f * k) = n then x (f * k) else 0 := by
  symm
  refine Finset.sum_bij_ne_zero (fun k _ _ => f * k) ?_ ?_ ?_ ?_
  · intro k hk hNonzero
    have h1 : a ^ (f * k) = n := by
      by_contra h
      simp [h] at hNonzero
    simp only [Finset.mem_Icc] at hk ⊢
    constructor
    · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hf.ne' (by omega))
    · rw [← h1]
      exact (Nat.lt_pow_self ha).le
  · intro leftIndex _ _ rightIndex _ _ h
    exact Nat.eq_of_mul_eq_mul_left hf h
  · intro j hj hNonzero
    have h1 : a ^ j = n ∧ f ∣ j := by
      by_contra h
      simp [h] at hNonzero
    obtain ⟨k, rfl⟩ := h1.2
    simp only [Finset.mem_Icc] at hj
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hj
      · exact h
    refine ⟨k, ?_, ?_, rfl⟩
    · simp only [Finset.mem_Icc]
      constructor
      · exact hk
      · calc k ≤ f * k := Nat.le_mul_of_pos_left k hf
          _ ≤ n := hj.2
    · simpa [h1.1] using hNonzero
  · intro k _ _
    simp [Nat.dvd_mul_right]

private lemma support_local_sum_subset_finite {F : Type} [Field F] [NumberField F] (n : ℕ)
    (h : {v : HeightOneSpectrum (𝓞 F) | Ideal.absNorm v.asIdeal ≤ n}.Finite)
    (t : HeightOneSpectrum (𝓞 F) → ℕ → ℂ) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then t v k else 0) ⊆ ↑h.toFinset := by
  intro v hvSupport
  rw [Function.mem_support] at hvSupport
  obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hvSupport
  have h1 : Ideal.absNorm v.asIdeal ^ k = n := by
    by_contra h'
    simp [h'] at hNonzero
  simp only [Finset.mem_Icc] at hk
  simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
  rw [← h1]
  exact Nat.le_self_pow (by omega) _

theorem mangoldt_lift_eq_sum_twists (hr : galoisCharacterRealization) (hab : ∀ a b : Gal(K'/K), a * b = b * a)
    (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (d : (Gal(K'/K) →* ℂˣ) → HeckeCharacter K)
    (hd : ∀ χ I, (d χ).toFun I = c.toFun I * (Chebotarev.realizingHeckeCharacter hr χ).toFun I)
    (T : Finset ℕ) (hT : ∀ p : Ideal (𝓞 K), p.IsMaximal → RayNormReciprocity.isRamifiedPrime K K' p →
      ∃ ℓ ∈ T, (ℓ : 𝓞 K) ∈ p)
    (n : ℕ) (hn : ∀ ℓ ∈ T, ¬ ℓ ∣ n) :
    c'.twistedMangoldt n = ∑ χ ∈ Chebotarev.galoisCharacters K K', (d χ).twistedMangoldt n := by
  classical
  have hK := ChebyshevBounds.finite_primes_absNorm_le (K := K) n
  have hL := ChebyshevBounds.finite_primes_absNorm_le (K := K') n
  have hR : ∀ χ : Gal(K'/K) →* ℂˣ, (d χ).twistedMangoldt n = ∑ v ∈ hK.toFinset,
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0 := by
    intro χ
    unfold HeckeCharacter.twistedMangoldt
    exact finsum_eq_sum_of_support_subset _ (support_local_sum_subset_finite n hK
      (fun v k => (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  have hPrimeSum : ∀ v : HeightOneSpectrum (𝓞 K), (∑ χ ∈ Chebotarev.galoisCharacters K K', ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ k = n then
        (d χ).toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n ∧
          v.asIdeal.inertiaDegIn (𝓞 K') ∣ k then
        c.toFun v.asIdeal ^ k *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    intro v
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    by_cases h : Ideal.absNorm v.asIdeal ^ k = n
    · simp only [h, true_and, ite_true]
      simp_rw [hd, mul_pow]
      rw [← Finset.sum_mul, ← Finset.mul_sum,
        Chebotarev.sum_characters_pow_eq hr hab v (Finset.mem_Icc.1 hk).1]
      split_ifs <;> ring
    · simp [h]
  have hA : c'.twistedMangoldt n = ∑ v ∈ hK.toFinset, ∑ k ∈ Finset.Icc 1 n,
      if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
        c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
          ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
            (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0 := by
    unfold HeckeCharacter.twistedMangoldt
    rw [finsum_eq_sum_of_support_subset _ (support_local_sum_subset_finite n hL
      (fun w k => c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ)))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun w => w.under (𝓞 K)) (t := hK.toFinset) ?maps]
    case maps =>
      intro w hw
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw ⊢
      rw [abs_norm_eq_abs_norm_under_pow_inertia_deg (K := K) w] at hw
      exact le_trans (Nat.le_self_pow (inertiaDegIn_pos (K' := K') _).ne' _) hw
    refine Finset.sum_congr rfl fun v _ => ?_
    have hForallOverV : ∀ w ∈ hL.toFinset.filter (fun w => w.under (𝓞 K) = v),
        (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm w.asIdeal ^ k = n then
          c'.toFun w.asIdeal ^ k * (Real.log (Ideal.absNorm w.asIdeal) : ℂ) else 0) =
        ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      intro w hw
      rw [Finset.mem_filter] at hw
      rw [hc', relNorm_eq_under_pow_inertiaDeg (K := K) w, abs_norm_eq_abs_norm_under_pow_inertia_deg (K := K) w, hw.2, toFun_pow2]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← pow_mul, ← pow_mul]
      split_ifs
      · push_cast [Real.log_pow]
        ring
      · rfl
    rw [Finset.sum_congr rfl hForallOverV, Finset.sum_const, nsmul_eq_mul]
    have hG : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
              (Real.log (Ideal.absNorm v.asIdeal) : ℂ)) else 0) =
        ((v.asIdeal.primesOver (𝓞 K')).ncard : ℂ) * ∑ k ∈ Finset.Icc 1 n,
          if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
            c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
              ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
          else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · push_cast
        ring
      · simp
    rw [hG]
    by_cases hc0 : (∑ k ∈ Finset.Icc 1 n,
        if Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n then
          c.toFun v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) *
            ((v.asIdeal.inertiaDegIn (𝓞 K') : ℂ) * (Real.log (Ideal.absNorm v.asIdeal) : ℂ))
        else 0) = 0
    · rw [hc0, mul_zero, mul_zero]
    congr 1
    obtain ⟨k, hk, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc0
    have h1 : Ideal.absNorm v.asIdeal ^ (v.asIdeal.inertiaDegIn (𝓞 K') * k) = n := by
      by_contra h
      simp [h] at hNonzero
    simp only [Finset.mem_Icc] at hk
    have hle : ∀ w : HeightOneSpectrum (𝓞 K'), w.under (𝓞 K) = v →
        Ideal.absNorm w.asIdeal ≤ n := by
      intro w hw
      rw [abs_norm_eq_abs_norm_under_pow_inertia_deg (K := K) w, hw, ← h1]
      exact Nat.pow_le_pow_right (one_lt_absNorm_prime v).le (Nat.le_mul_of_pos_right _ (by omega))
    have hPrimesOverEq : v.asIdeal.primesOver (𝓞 K') = (fun w : HeightOneSpectrum (𝓞 K') => w.asIdeal) ''
        ↑(hL.toFinset.filter (fun w => w.under (𝓞 K) = v)) := by
      ext Q
      constructor
      · rintro ⟨hQ, hlo⟩
        have hNonzero : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
        let w : HeightOneSpectrum (𝓞 K') := ⟨Q, hQ, hNonzero⟩
        have hw : w.under (𝓞 K) = v :=
          HeightOneSpectrum.ext (hlo.over.symm : Q.under (𝓞 K) = v.asIdeal)
        exact ⟨w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hL.mem_toFinset.mpr (hle w hw), hw⟩),
          rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hUnderEqV : w.under (𝓞 K) = v := (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
        exact ⟨w.isPrime, ⟨(congrArg HeightOneSpectrum.asIdeal hUnderEqV).symm⟩⟩
    rw [hPrimesOverEq, Set.ncard_image_of_injective _ (fun a b h => HeightOneSpectrum.ext h),
      Set.ncard_coe_finset]
  rw [hA, Finset.sum_congr rfl fun χ _ => hR χ]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hPrimeSum v]
  have hNormInertiaRel := sum_pow_divisible_reindex (Ideal.absNorm v.asIdeal) (v.asIdeal.inertiaDegIn (𝓞 K')) n
    (one_lt_absNorm_prime v) (inertiaDegIn_pos v) (fun j => c.toFun v.asIdeal ^ j *
      ((((v.asIdeal.primesOver (𝓞 K')).ncard * v.asIdeal.inertiaDegIn (𝓞 K') : ℕ) : ℂ) *
        (Real.log (Ideal.absNorm v.asIdeal) : ℂ)))
  beta_reduce at hNormInertiaRel
  exact hNormInertiaRel.symm

end

end Deduction2.ZetaDivisibility
