/- Reading edition
Proves scaling identities for cross energy and bounded steps, compares approximants with
equal scaled weights, and controls profiles dominated by rounding excess.
-/

module
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.W.WeightPairingNormEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ScaledProfileEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem crossEnergy_smul_smul (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    crossEnergy n (c • a) (d • b) = (c : ℝ) * d * crossEnergy n a b := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem toBoundedStep_smul (c : ℝ≥0) (P : WeightSystem) (h η : ℝ) : (c • P).toBoundedStep h η = c • P.toBoundedStep h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [WeightSystem.toBoundedStep, hμ]

theorem dist_smul_le_of_smul_weights_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
    (J : w.VanishingWeights sc q a) (J' : w.VanishingWeights sc q b) (c d : ℝ≥0) (hcd : c • a = d • b) {X : SampleDomain → ZMod q} (hX : Uniform2 X) :
    dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T) := by
  have h1 := J.normSq_sub_crossEnergy_le w hX
  have h2 := J'.normSq_sub_crossEnergy_le w hX
  have h3 := J.abs_inner_sub_le_norm_mul_dist w J' hX
  set E := 100 * sc.e * sc.T with hE
  have hENonneg : 0 ≤ E := by
    have := sc.tPowInvPos
    have : (0 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
    positivity
  have hG : (c : ℝ) ^ 2 * crossEnergy sc.n a a + (d : ℝ) ^ 2 * crossEnergy sc.n b b -
      2 * (c * d * crossEnergy sc.n a b) = 0 := by
    have e1 : (c : ℝ) ^ 2 * crossEnergy sc.n a a = crossEnergy sc.n (c • a) (c • a) := by
      rw [crossEnergy_smul_smul]; ring
    have e2 : (d : ℝ) ^ 2 * crossEnergy sc.n b b = crossEnergy sc.n (d • b) (d • b) := by
      rw [crossEnergy_smul_smul]; ring
    have hScaleEq : (c : ℝ) * d * crossEnergy sc.n a b = crossEnergy sc.n (c • a) (d • b) := by
      rw [crossEnergy_smul_smul]
    rw [e1, e2, hScaleEq, hcd]
    ring
  have hDistSqEq : dist (c • J.Y X) (d • J'.Y X) ^ 2 =
      (c : ℝ) ^ 2 * norm2 (J.Y X) ^ 2 + (d : ℝ) ^ 2 * norm2 (J'.Y X) ^ 2 - 2 * (c * d * pairing2 (J.Y X) (J'.Y X)) := by
    have hip : pairing2 (c • J.Y X) (d • J'.Y X) = c * d * pairing2 (J.Y X) (J'.Y X) := by
      rw [inner_smul_smul]
    rw [← hip]
    unfold pairing2
    rw [normOf_smul, normOf_smul]
    ring
  have hc0 : (0 : ℝ) ≤ c := c.2
  have hDNonneg : (0 : ℝ) ≤ d := d.2
  have hb1 := abs_le.1 h1
  have hb2 := abs_le.1 h2
  have hAbsBounds := abs_le.1 h3
  have hsq : dist (c • J.Y X) (d • J'.Y X) ^ 2 ≤ (((c : ℝ) + d) * Real.sqrt E) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hENonneg, hDistSqEq]
    have hCTermLe : (c : ℝ) ^ 2 * norm2 (J.Y X) ^ 2 ≤ (c : ℝ) ^ 2 * (crossEnergy sc.n a a + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hDTermLe : (d : ℝ) ^ 2 * norm2 (J'.Y X) ^ 2 ≤ (d : ℝ) ^ 2 * (crossEnergy sc.n b b + E) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have hCrossLower : (c : ℝ) * d * (crossEnergy sc.n a b - E) ≤ c * d * pairing2 (J.Y X) (J'.Y X) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc0 hDNonneg)
    nlinarith [hG]
  exact (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg (add_nonneg hc0 hDNonneg) (Real.sqrt_nonneg _))
    (by norm_num)).1 hsq

theorem roundingExcess_le_one (r : ℕ) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (k : ℤ) : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≤ 1 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  split_ifs
  · rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  · exact le_rfl
  · exact zero_le_one
  · exact zero_le_one

theorem roundingExcess_zero_of_row_ge {r : ℕ} (hr : 1 ≤ r) (η : ℝ) (k₀ : ℤ) (i j : ℕ) (hj : r ≤ j) (k : ℤ) :
    DefectVanishesOn.extendedProfile3 r η k₀ i j k = 0 := by
  unfold DefectVanishesOn.extendedProfile3 DefectVanishesOn.shiftedRampWeight
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hj' : (r : ℝ) ≤ j := by exact_mod_cast hj
  split_ifs with h1 h2 h3
  · rw [Real.toNNReal_eq_zero, sub_nonpos, le_div_iff₀ hr']
    have : (0 : ℝ) ≤ i := by positivity
    linarith
  · omega
  · rfl
  · rfl

theorem roundingExcess_support {r : ℕ} {η : ℝ} {k₀ : ℤ} (hη : 0 < η) (hk₀ : k₀ ≤ 0) (i j : ℕ) (k : ℤ) (h : DefectVanishesOn.extendedProfile3 r η k₀ i j k ≠ 0) :
    k₀ ≤ k ∧ k < logTwoIndex η := by
  unfold DefectVanishesOn.extendedProfile3 at h
  unfold logTwoIndex
  split_ifs at h with h1 h2
  · exact ⟨le_trans hk₀ h1.1, h1.2⟩
  · refine ⟨h2.1, lt_of_lt_of_le h2.2 ?_⟩
    exact Int.ceil_nonneg (div_pos (Real.log_pos one_lt_two) hη).le
  all_goals exact absurd rfl h

theorem smul_preserves_profile_bounds {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : ParameterSet h η β r k₀) {P : WeightSystem} {i : ℕ} (c : ℝ≥0) (hc : c ≤ 1)
    (hDecay4 : ∀ j k, (P j k : ℝ) ≤ r * ((P j k : ℝ) - P (j + 1) k))
    (hle : ∀ j k, P j k ≤ DefectVanishesOn.extendedProfile3 r η k₀ i j k) :
    (c • P).withinBounds r k₀ (logTwoIndex η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.one_le_r
  have hanti : ∀ k, Antitone fun j => P j k := by
    intro k
    refine antitone_nat_of_succ_le fun j => ?_
    have h1 := hDecay4 j k
    have h0 : (0 : ℝ) ≤ P j k := (P j k).2
    have : ((P (j + 1) k : ℝ≥0) : ℝ) ≤ P j k := by
      by_contra hlt
      push Not at hlt
      have : (r : ℝ) * ((P j k : ℝ) - P (j + 1) k) < 0 := mul_neg_of_pos_of_neg hr (by linarith)
      linarith
    exact_mod_cast this
  refine ⟨fun k j j' hJJCond => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hanti k hJJCond
  · simp only [Pi.smul_apply, smul_eq_mul]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc ((hle j k).trans (roundingExcess_le_one r η k₀ i j k))
      _ = 1 := one_mul 1
  · simp only [Pi.smul_apply, smul_eq_mul]
    have := le_antisymm ((hle j k).trans (roundingExcess_zero_of_row_ge hN.one_le_r η k₀ i j hj k).le) (by positivity)
    rw [this, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul] at hjk
    have hP : P j k ≠ 0 := fun h0 => hjk (by rw [h0, mul_zero])
    refine roundingExcess_support (r := r) hN.etaPos hN.hKZeroNonpos i j k fun h0 => hP ?_
    exact le_antisymm ((hle j k).trans h0.le) (by positivity)

end ZetaTheory.SieveParams.ScaledProfileEstimates
