/- Reading edition
Combines central value and period estimates with prime-power divisibility, point-count
bounds and control of logarithmic growth to bound integers dividing the central period
ratio.
-/

module
public import P.Consequences.E.EllipticLSeriesAndRegulatorBoundCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma dvd_nat_abs_of_padic_val_le {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (hWitness : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have hkReal : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr hkReal), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := hWitness p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_sq_le_rpow2 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma point_count_bounds_of_trace_sq_le {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_dvd_discr_dvd_weighted_radical {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ curveWeightedRadical W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold curveWeightedRadical weightedRadical
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

theorem assemble_central_period_ratio_bound : CentralPeriodRatioBoundAssembly := by
  intro hIntegralScale hCoeff hIter5 hConductorBound2 hPeriodMultiplier hRestrict hInvariant hSzpiro hCurveAux δ hδ
  obtain ⟨C₁, hC₁⟩ := hPeriodMultiplier
  obtain ⟨C₂, hC₂⟩ := hInvariant
  obtain ⟨C₃, hC3⟩ := hSzpiro 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, hC4_2⟩ := hCurveAux (δ / 4) (by positivity)
  refine ⟨3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2) * C₃ / c₄, ?_⟩
  intro W L M f G θ hW hG hθ Ω hOmegaPos r hr hGOne n hn hnNonneg
  obtain ⟨hΔ, hMin2, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : satisfiesWeierstrassRecurrence W a := hIntegralScale W hΔ hMin2
  have hR : satisfiesDivisorSqrtBound a := hCoeff W a hE
  obtain ⟨c, hc1, hConstBound2, hGenCond⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, hLogHeight2, hLogMax, hCastNe⟩ := hC₂ M hM
  have hNM : curveWeightedRadical W ∣ M := hConductorBound2 W M f a hΔ hE hf
  have hNotDvdDelta : ¬ (l : ℤ) ∣ W.Δ := fun h => hLogMax (dvd_trans (prime_dvd_discr_dvd_weighted_radical hLogHeight2 hΔ h) hNM)
  obtain ⟨γ, hγ, hGammaEq3⟩ := hRestrict W M l f a G hM hE hf hG hLogHeight2 hLogMax hNotDvdDelta
  obtain ⟨htPos, hLe2⟩ := point_count_bounds_of_trace_sq_le hLogHeight2.two_le ((hIter5 W l hLogHeight2).1 hNotDvdDelta)
  set t : ℤ := (l : ℤ) + 1 - primeTrace W l with ht
  have hmem := hGenCond γ hγ I
  rw [← hGammaEq3] at hmem
  have hNormProd : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (hOmegaPos _).mp hNormProd
  have hOmegaNonneg : Ω ≠ 0 := by
    rintro rfl
    apply hGOne
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply hGOne
    rw [hr]
    simp
  have hCast : (c : ℝ) * t * r = k := mul_right_cancel₀ hOmegaNonneg (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg htPos.le]
  have hMBound2 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have hQAux4 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [hMBound2]
      exact hCast
    exact_mod_cast this
  have hdvd := dvd_nat_abs_of_padic_val_le hnNonneg hm0 hr0 hQAux4 hn
  have hkReal : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [hQAux4]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hkReal) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have hGStep : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have hAbsPos2 : 0 < |Ω| := abs_pos.mpr hOmegaNonneg
  have app_eval_step_le : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have hkm2 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← hCast, ← hMBound2, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hAbsOmegaNeZero : |Ω| ≠ 0 := hAbsPos2.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [hGStep, hkm2]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMBound : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have hFirstConstantNonneg : 0 ≤ C₁ := by
    by_contra h
    rw [not_le] at h
    have : (c : ℝ) ≥ 1 := by exact_mod_cast hc1
    nlinarith
  have hC2Pos2 : 0 ≤ C₂ := by
    by_contra h
    rw [not_le] at h
    have : (l : ℝ) ≥ 2 := by exact_mod_cast hLogHeight2.two_le
    nlinarith
  have hmb : (m : ℝ) ≤ 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have hCube2 : (t : ℝ) ≤ 3 * l := by exact_mod_cast hLe2
    have hClosed4 : (c : ℝ) * l ≤ (C₁ * log (2 * M)) * (C₂ * log (2 * M)) :=
      mul_le_mul hConstBound2 hCastNe (Nat.cast_nonneg _) (by positivity)
    have hlog := log_sq_le_rpow2 hM1 hδ
    rw [hMBound2]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left hCube2 (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((C₁ * log (2 * M)) * (C₂ * log (2 * M))) := by linarith
      _ = 3 * C₁ * C₂ * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
  have hCoeffBound2 : ‖G 1‖ ≤ C₃ * (M : ℝ) ^ (θ + δ / 4) := by
    have := hC3 M f a G θ hM hf hE.2.1 hR hG hθ
    rwa [iteratedDeriv_zero] at this
  have hNBound : (0 : ℝ) < curveWeightedRadical W := by exact_mod_cast Nat.pos_of_dvd_of_pos hNM hM
  have hNLeMul : (curveWeightedRadical W : ℝ) ≤ M := by exact_mod_cast Nat.le_of_dvd hM hNM
  have hInvOmegaBound : |Ω|⁻¹ ≤ (M : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have hM4 : (Ω : ℂ) ∈ L.lattice := (hOmegaPos Ω).mpr ⟨1, by simp⟩
    have h1 := (hC4_2 W hΔ hMin2).2 L hL (Ω : ℂ) hM4 (Complex.ofReal_ne_zero.mpr hOmegaNonneg)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 : (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ (curveWeightedRadical W : ℝ) ^ (-(1 / 2 + δ / 4)) :=
      rpow_le_rpow_of_nonpos hNBound hNLeMul (by linarith)
    have h3 : c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)) ≤ |Ω| :=
      le_trans (mul_le_mul_of_nonneg_left h2 hc₄.le) h1
    have h4 : 0 < c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (M : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h3
      _ = (M : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg hMBound.le]
        field_simp
  have hPowBound8 : (M : ℝ) ^ (1 / 2 + θ + δ) =
      (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) * (M : ℝ) ^ (1 / 2 + δ / 4) := by
    rw [← rpow_add hMBound, ← rpow_add hMBound]
    congr 1
    ring
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := app_eval_step_le
    _ ≤ (3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (C₃ * (M : ℝ) ^ (θ + δ / 4)) * ((M : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb hCoeffBound2 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          hInvOmegaBound (inv_nonneg.mpr hAbsPos2.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) hCoeffBound2)
    _ = 3 * C₁ * C₂ * (16 * 2 ^ (δ / 2) / δ ^ 2) * C₃ / c₄ * (M : ℝ) ^ (1 / 2 + θ + δ) := by
        rw [hPowBound8]
        ring

end ArithmeticResults
