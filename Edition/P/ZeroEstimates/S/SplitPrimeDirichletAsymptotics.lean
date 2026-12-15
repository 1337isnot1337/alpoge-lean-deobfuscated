/- Reading edition
Defines Dirichlet series terms for split primes and prime ideals of prime norm over a
Galois number field, decomposes their sum via discriminant prime factors, and bounds the
logarithmic pole as ε → 0⁺.
-/

module

public import P.ZeroEstimates.D.DedekindZetaExponentialPrimeExpansion
public import P.ZeroEstimates.F.FrobeniusSharesAndSplittingCounts

@[expose] public section

namespace ZeroEstimates

open Real Filter Topology NumberField

variable (L : Type*) [Field L] [NumberField L]

open scoped Classical in
noncomputable def splitPrimeTerm (ε : ℝ) (n : ℕ) : ℝ :=
  if n ∈ splitPrimes L then (n : ℝ) ^ (-(1 + ε)) else 0

noncomputable def primeNormTerm (ε : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then (primesOfNormCount L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) else 0

theorem not_mem_splitPrimes_of_dvd_discr {n : ℕ} (hd : (n : ℤ) ∣ discr L) : n ∉ splitPrimes L := by
  rintro ⟨_, h⟩
  simp [frobeniusShare, hd] at h

theorem splitPrimeTerm_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ splitPrimeTerm L ε n := by
  unfold splitPrimeTerm
  split_ifs <;> positivity

theorem summable_splitPrimeTerm {ε : ℝ} (hε : 0 < ε) : Summable (splitPrimeTerm L ε) := by
  refine Summable.of_nonneg_of_le (splitPrimeTerm_nonneg L ε) (fun n => ?_)
    (Real.summable_nat_rpow.mpr (by linarith : -(1 + ε) < -1))
  unfold splitPrimeTerm
  split_ifs
  · exact le_rfl
  · positivity

theorem tsum_primeNormTerm_coe_complex (ε : ℝ) :
    ((∑' n, primeNormTerm L ε n : ℝ) : ℂ) =
      ∑' p : Nat.Primes, (primesOfNormCount L p : ℂ) * (p : ℂ) ^ (-((1 + ε : ℝ) : ℂ)) := by
  have h1 : ∑' n, primeNormTerm L ε n =
      ∑' p : Nat.Primes, (primesOfNormCount L p : ℝ) * (p : ℝ) ^ (-(1 + ε)) := by
    rw [← tsum_subtype_eq_of_support_subset (s := {n : ℕ | n.Prime})
      (fun n hn => by
        by_contra h
        simp only [Set.mem_ofPred_eq] at h
        exact hn (by simp [primeNormTerm, h]))]
    exact tsum_congr fun p => by simp [primeNormTerm, show Nat.Prime (p : ℕ) from p.2]
  rw [h1, Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _)]
  push_cast
  ring_nf

noncomputable def discrPrimeFactors : Finset ℕ :=
  (discr L).natAbs.primeFactors

theorem mem_discrPrimeFactors {n : ℕ} : n ∈ discrPrimeFactors L ↔ n.Prime ∧ (n : ℤ) ∣ discr L := by
  rw [discrPrimeFactors, Nat.mem_primeFactors, Int.ofNat_dvd_left]
  constructor
  · rintro ⟨h1, h2, _⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, Int.natAbs_ne_zero.mpr (discr_ne_zero L)⟩

open scoped Classical in
theorem primeNormTerm_eq_split_add_discr [IsGalois ℚ L] (ε : ℝ) (n : ℕ) :
    primeNormTerm L ε n = Module.finrank ℚ L * splitPrimeTerm L ε n +
      if n ∈ discrPrimeFactors L then primeNormTerm L ε n else 0 := by
  by_cases hD : n ∈ discrPrimeFactors L
  · have hs := not_mem_splitPrimes_of_dvd_discr L ((mem_discrPrimeFactors L).1 hD).2
    simp [splitPrimeTerm, hs, hD]
  · simp only [hD, ↓reduceIte, add_zero]
    by_cases hp : n.Prime
    · have hd : ¬ (n : ℤ) ∣ discr L := fun h => hD ((mem_discrPrimeFactors L).2 ⟨hp, h⟩)
      simp only [primeNormTerm, hp, ↓reduceIte, primesOfNormCount_galois L hp hd, splitPrimeTerm]
      split_ifs <;> simp
    · have hs : n ∉ splitPrimes L := fun h => hp h.1
      simp [primeNormTerm, splitPrimeTerm, hp, hs]

theorem primeNormTerm_nonneg (ε : ℝ) (n : ℕ) : 0 ≤ primeNormTerm L ε n := by
  unfold primeNormTerm
  split_ifs <;> positivity

theorem primeNormTerm_le_primesOfNormCount {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    primeNormTerm L ε n ≤ primesOfNormCount L n := by
  unfold primeNormTerm
  split_ifs with hp
  · have h1 : (n : ℝ) ^ (-(1 + ε)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hp.one_lt.le) (by linarith)
    calc (primesOfNormCount L n : ℝ) * (n : ℝ) ^ (-(1 + ε)) ≤ (primesOfNormCount L n : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
      _ = primesOfNormCount L n := mul_one _
  · exact Nat.cast_nonneg _

open scoped Classical in
theorem tsum_primeNormTerm_eq_split_add_discr [IsGalois ℚ L] {ε : ℝ} (hε : 0 < ε) :
    ∑' n, primeNormTerm L ε n =
      Module.finrank ℚ L * ∑' n, splitPrimeTerm L ε n + ∑ n ∈ discrPrimeFactors L, primeNormTerm L ε n := by
  have hfin : ∀ n ∉ discrPrimeFactors L,
      (if n ∈ discrPrimeFactors L then primeNormTerm L ε n else 0) = 0 := fun n hn => by simp [hn]
  rw [tsum_congr (primeNormTerm_eq_split_add_discr L ε), Summable.tsum_add ((summable_splitPrimeTerm L hε).mul_left _)
    (summable_of_ne_finset_zero hfin), tsum_mul_left, tsum_eq_sum hfin]
  congr 1
  exact Finset.sum_congr rfl fun n hn => by simp [hn]

theorem split_prime_dirichlet_log_bound [IsGalois ℚ L] :
    ∃ K : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Module.finrank ℚ L * ∑' n, splitPrimeTerm L ε n - Real.log (1 / ε)| ≤ K := by
  obtain ⟨h, hh, heq⟩ := dedekindZeta_eq_exp_prime_sum L
  set ρ : ℝ := ‖((dedekindZeta_residue L : ℝ) : ℂ)‖ with hRhoDef
  have hρ : ρ ≠ 0 := by
    rw [hRhoDef, Complex.norm_real]
    exact norm_ne_zero_iff.mpr (dedekindZeta_residue_ne_zero L)
  set K' : ℝ := ∑ n ∈ discrPrimeFactors L, (primesOfNormCount L n : ℝ) with hK'
  have hopen : IsOpen {w : ℂ | 1 / 2 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hContAt : ContinuousAt h 1 :=
    (hh.differentiableAt (hopen.mem_nhds (show (1 : ℝ) / 2 < (1 : ℂ).re by
      rw [Complex.one_re]; norm_num))).continuousAt
  have hw : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto' 0 1
      (by simp)).mono_left nhdsWithin_le_nhds
  have hw1 : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_const.add continuous_id).tendsto' 0 1 (by simp)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      show 1 < 1 + ε
      have : (0 : ℝ) < ε := hε
      linarith
  have hres := ((Real.continuousAt_log hρ).tendsto.comp
    ((tendsto_sub_one_mul_dedekindZeta_nhdsGT L).comp hw1).norm)
  have hEventually := (Metric.tendsto_nhds.mp hres) 1 one_pos
  have hNormBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h ((1 + ε : ℝ) : ℂ)‖ < ‖h 1‖ + 1 :=
    hw.eventually (hContAt.norm.eventually (eventually_lt_nhds (by linarith)))
  refine ⟨(|Real.log ρ| + 1) + (‖h 1‖ + 1) + K', ?_⟩
  filter_upwards [hEventually, hNormBound, self_mem_nhdsWithin] with ε hl hb hε
  have hε0 : (0 : ℝ) < ε := hε
  set w : ℂ := ((1 + ε : ℝ) : ℂ) with hwDef
  have hOneLtRe : 1 < w.re := by
    rw [hwDef, Complex.ofReal_re]
    linarith
  set S := ∑' n, primeNormTerm L ε n with hS
  have hnorm : ‖dedekindZeta L w‖ = Real.exp (S + (h w).re) := by
    rw [heq w hOneLtRe, ← tsum_primeNormTerm_coe_complex, Complex.norm_exp, Complex.add_re,
      Complex.ofReal_re]
  have hLogZetaEq : Real.log ‖dedekindZeta L w‖ = S + (h w).re := by
    rw [hnorm, Real.log_exp]
  have hpos : 0 < ‖dedekindZeta L w‖ := by
    rw [hnorm]
    exact Real.exp_pos _
  have hl' : |Real.log ε + Real.log ‖dedekindZeta L w‖ - Real.log ρ| < 1 := by
    have e : ‖(((1 + ε : ℝ) : ℂ) - 1) * dedekindZeta L w‖ = ε * ‖dedekindZeta L w‖ := by
      rw [norm_mul]
      congr 1
      rw [show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hε0]
    rw [← Real.log_mul hε0.ne' hpos.ne', ← e, ← Real.dist_eq]
    simpa [Function.comp_def, hwDef] using hl
  have hD := tsum_primeNormTerm_eq_split_add_discr L hε0
  have hD0 : 0 ≤ ∑ n ∈ discrPrimeFactors L, primeNormTerm L ε n :=
    Finset.sum_nonneg fun n _ => primeNormTerm_nonneg L ε n
  have hD1 : ∑ n ∈ discrPrimeFactors L, primeNormTerm L ε n ≤ K' :=
    Finset.sum_le_sum fun n _ => primeNormTerm_le_primesOfNormCount L hε0 n
  have hReLe : |(h w).re| ≤ ‖h 1‖ + 1 := (Complex.abs_re_le_norm _).trans hb.le
  have hLogZetaBound : |Real.log ε + Real.log ‖dedekindZeta L w‖| ≤ |Real.log ρ| + 1 := by
    have := abs_sub_abs_le_abs_sub (Real.log ε + Real.log ‖dedekindZeta L w‖) (Real.log ρ)
    linarith
  have hSumEq : Module.finrank ℚ L * ∑' n, splitPrimeTerm L ε n - Real.log (1 / ε) =
      (Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ discrPrimeFactors L, primeNormTerm L ε n := by
    rw [hLogZetaEq, one_div, Real.log_inv, hS, hD]
    ring
  rw [hSumEq]
  calc |(Real.log ε + Real.log ‖dedekindZeta L w‖) - (h w).re -
        ∑ n ∈ discrPrimeFactors L, primeNormTerm L ε n|
      ≤ |Real.log ε + Real.log ‖dedekindZeta L w‖| + |(h w).re| +
          |∑ n ∈ discrPrimeFactors L, primeNormTerm L ε n| := by
        refine (abs_sub _ _).trans ?_
        exact add_le_add (abs_sub _ _) le_rfl
    _ ≤ (|Real.log ρ| + 1) + (‖h 1‖ + 1) + K' := by
        rw [abs_of_nonneg hD0]
        linarith

end ZeroEstimates
