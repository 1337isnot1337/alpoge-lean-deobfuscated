/- Reading edition
The sum of `Real.log P` over prime divisors in a finite set is at most `Real.log |(d : ℝ)|`
for nonzero `d`. For most good primes, distinct integers `ν u` stay distinct modulo `P` and
stay different from `s`. This assumes `100 ≤ T`, `(k : ℝ) ≤ T ^ ((1 : ℝ) / 100)`, `1 ≤ H`,
`Real.log H ≤ T ^ ((1 : ℝ) / 100)`, every `|ν u|` and `|s|` at most `H`, and
`T ^ (c₁ + 2) ≤ ω.Λ`. The exceptional bound is `(T ^ c₁)⁻¹`.

Warnings: `hBlockEstimate2` is the defining equation for `distinctPairs`, not a block
estimate. The namespace `IsAdmissibleZeta` states no admissibility or zeta result in this
module.
-/

module
public import P.ZeroEstimates.P.PrimeWeightingSelectionAndConstruction

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.PrimeResidueSeparation

open ZeroEstimates

theorem sum_log_prime_divisors_le_log_abs (A : Finset Nat.Primes) {d : ℤ} (hd : d ≠ 0) :
    ∑ P ∈ A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) ≤ Real.log |(d : ℝ)| := by
  classical
  set B := A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d)
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hsub : B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩ ⊆ d.natAbs.primeFactors := by
    intro p hp
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨P, hP, rfl⟩ := hp
    have hPDvdD : ((P : ℕ) : ℤ) ∣ d := (Finset.mem_filter.mp hP).2
    exact Nat.mem_primeFactors.mpr ⟨P.2, Int.natCast_dvd.mp hPDvdD, hn⟩
  have h1 : ∑ P ∈ B, Real.log (P : ℕ) ≤ ∑ p ∈ d.natAbs.primeFactors, Real.log p := by
    have e : ∑ p ∈ B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩, Real.log (p : ℝ)
        = ∑ P ∈ B, Real.log ((P : ℕ) : ℝ) := Finset.sum_map _ _ _
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ d.natAbs.primeFactors, Real.log p = Real.log ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h3 : ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) ≤ |(d : ℝ)| := by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd d.natAbs)
    have habs : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← habs]; exact_mod_cast hle
  have hpos : (0 : ℝ) < ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  calc ∑ P ∈ B, Real.log (P : ℕ) ≤ _ := h1
    _ = _ := h2
    _ ≤ Real.log |(d : ℝ)| := Real.log_le_log hpos h3

theorem most_primes_injective_and_avoid (ω : PrimeWeights2) (c₁ : ℕ) {T H : ℝ} {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective ν)
    (s : ℤ) (hs : ∀ u, s ≠ ν u) (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ ((1 : ℝ) / 100)) (hH : 1 ≤ H)
    (hLogHLe : Real.log H ≤ T ^ ((1 : ℝ) / 100)) (hν : ∀ u, (|ν u| : ℝ) ≤ H) (hAbsSLeH : (|s| : ℝ) ≤ H)
    (hΛ : T ^ (c₁ + 2) ≤ ω.Λ) :
    ω.ForMostGoodPrimes (T ^ c₁)⁻¹ fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (ν v : ZMod P) ≠ (s : ZMod P) := by
  classical
  set distinctPairs : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2) with hBlockEstimate2
  set f : Nat.Primes → ℝ := fun P =>
    (∑ p ∈ distinctPairs, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) +
      ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 with hf
  have hFNonneg : ∀ P, 0 ≤ f P := fun P => by
    simp only [hf]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have hLogTwoHNonneg : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hdiff : ∀ d : ℤ, d ≠ 0 → |(d : ℝ)| ≤ 2 * H →
      ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log (2 * H) := by
    intro d hd hDBound
    have hd' : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    calc ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ)
        = ∑ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
      _ ≤ Real.log |(d : ℝ)| := sum_log_prime_divisors_le_log_abs ω.S hd
      _ ≤ Real.log (2 * H) := Real.log_le_log hd' hDBound
  have hνs : ∀ u v, |((ν u - ν v : ℤ) : ℝ)| ≤ 2 * H := fun u v => by
    push_cast
    have := abs_sub (ν u : ℝ) (ν v); have := hν u; have := hν v; linarith
  have hAbsSubNuLe : ∀ u, |((s - ν u : ℤ) : ℝ)| ≤ 2 * H := fun u => by
    push_cast
    have := abs_sub (s : ℝ) (ν u); have := hν u; linarith
  have hB : ∑ P ∈ ω.S, f P * Real.log (P : ℕ) ≤ ((k : ℝ) ^ 2 + k) * Real.log (2 * H) := by
    simp only [hf, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := ω.S) (t := distinctPairs), Finset.sum_comm (s := ω.S) (t := Finset.univ)]
    have hpc : (distinctPairs.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : distinctPairs.card ≤ k * k := by
        calc distinctPairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp
      rw [sq]; exact_mod_cast this
    have e1 : ∑ p ∈ distinctPairs, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) ^ 2 * Real.log (2 * H) := by
      calc _ ≤ ∑ _p ∈ distinctPairs, Real.log (2 * H) := Finset.sum_le_sum fun p hp => by
            refine hdiff _ ?_ (hνs _ _)
            have hPairNe : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            exact sub_ne_zero.mpr (hinj.ne hPairNe)
        _ = distinctPairs.card * Real.log (2 * H) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpc hLogTwoHNonneg
    have e2 : ∑ u : Fin k, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) * Real.log (2 * H) := by
      calc _ ≤ ∑ _u : Fin k, Real.log (2 * H) :=
            Finset.sum_le_sum fun u _ => hdiff _ (sub_ne_zero.mpr (hs u)) (hAbsSubNuLe u)
        _ = _ := by simp
    linarith
  have hM := ω.forMost_lt_of_weighted_log_sum f hFNonneg one_pos hB
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hM ?_ ?_
  ·
    set t : ℝ := T ^ ((1 : ℝ) / 100) with ht
    have hTPos : (0 : ℝ) < T := by linarith
    have hOneLeSmallT : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
    have hPowHundredEqT : t ^ (100 : ℕ) = T := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
    have hCubeLeT : t ^ (3 : ℕ) ≤ T := by
      rw [← hPowHundredEqT]; exact pow_le_pow_right₀ hOneLeSmallT (by norm_num)
    have hLogTwoLeOne : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlH : Real.log (2 * H) ≤ 2 * t := by
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    have hKCastNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hKSqAddKLe : (k : ℝ) ^ 2 + k ≤ 2 * t ^ 2 := by nlinarith
    have hKLogLeTSq : ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := by
      calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ (2 * t ^ 2) * (2 * t) :=
            mul_le_mul hKSqAddKLe hlH hLogTwoHNonneg (by positivity)
        _ = 4 * t ^ (3 : ℕ) := by ring
        _ ≤ 4 * T := by linarith
        _ ≤ T ^ 2 := by nlinarith
    have hTPowPos : (0 : ℝ) < T ^ c₁ := pow_pos hTPos _
    rw [one_mul, div_le_iff₀ ω.lambda_pos2]
    calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := hKLogLeTSq
      _ = (T ^ c₁)⁻¹ * T ^ (c₁ + 2) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * ω.Λ := mul_le_mul_of_nonneg_left hΛ (inv_nonneg.mpr hTPowPos.le)
  ·
    intro P _ hP
    have hNotDvdPairDiff : ∀ p ∈ distinctPairs, ¬ ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 := by
      intro p hp hDvdSub
      have h1 : (1 : ℝ) ≤ ∑ p ∈ distinctPairs, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun p : Fin k × Fin k => if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) hp
        simpa [hDvdSub] using this
      have h2 : (0 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    have hNotDvdSubNu : ∀ u, ¬ ((P : ℕ) : ℤ) ∣ s - ν u := by
      intro u hDvdSub
      have h1 : (1 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun u : Fin k => if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ u)
        simpa [hDvdSub] using this
      have h2 : (0 : ℝ) ≤ ∑ p ∈ distinctPairs, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    refine ⟨fun u v huv => ?_, fun v hV => ?_⟩
    · by_contra hPairNe
      have hDvdSub : ((P : ℕ) : ℤ) ∣ ν v - ν u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp huv
      exact hNotDvdPairDiff (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPairNe⟩) (by
        have := dvd_neg.mpr hDvdSub; simpa using this)
    · exact hNotDvdSubNu v ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hV)

end ZetaTheory.IsAdmissibleZeta.PrimeResidueSeparation
