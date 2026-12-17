/- Reading edition
Proves `profile_pairing_smul_smul`,
`crossEnergy n (c • a) (d • b) = (c : ℝ) * d * crossEnergy n a b`; `to_bounded_step_smul`,
`(c • P).toBoundedStep h η = c • P.toBoundedStep h η`; `dist_smul_le_of_smul_profiles_eq`,
that `J : w.VanishingWeights sc q a`, `J' : w.VanishingWeights sc q b`, `hcd : c • a = d • b`,
and `hX : Uniform2 X` imply `dist (c • J.Y X) (d • J'.Y X) ≤ ((c : ℝ) + d) * Real.sqrt (100 * sc.e * sc.T)`;
and `exists_weight_rescaling_bound`, that there is `c : ℕ` such that
`ParameterSet h η β r k₀`,
`ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0`, `radius3 ≤ Real.log Q`,
and `Real.log Q ≤ US` imply every `J` of
`w.VanishingWeights sc Q ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η)` admits
a `vanishingFamily` of `w.VanishingWeights sc Q ((normalizedWeight h η β r k₀ x).toBoundedStep h η)`
with `ControlledApprox` between
`StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)`
and `GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily` at bound
`(shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))`.
Warning: `nondegenerate_family_iff` is applied to a `Uniform2` hypothesis and split into
uniformity and independence, not nondegeneracy.
-/

module
public import P.Zeta.N.NormalizedWeightProperties
public import P.Zeta.H.HarmonicBalanceParameterBundle
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.I.IndependentFiltrationBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WeightRescalingTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.ProjectiveLineShells ZetaTheory.SieveParams

theorem profile_pairing_smul_smul (n : ℕ) (c d : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    crossEnergy n (c • a) (d • b) = (c : ℝ) * d * crossEnergy n a b := by
  unfold crossEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem to_bounded_step_smul (c : ℝ≥0) (P : WeightSystem) (h η : ℝ) : (c • P).toBoundedStep h η = c • P.toBoundedStep h η := by
  funext j μ
  by_cases hμ : 0 < μ <;> simp [WeightSystem.toBoundedStep, hμ]

theorem dist_smul_le_of_smul_profiles_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0}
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
      rw [profile_pairing_smul_smul]; ring
    have e2 : (d : ℝ) ^ 2 * crossEnergy sc.n b b = crossEnergy sc.n (d • b) (d • b) := by
      rw [profile_pairing_smul_smul]; ring
    have hScaleEq : (c : ℝ) * d * crossEnergy sc.n a b = crossEnergy sc.n (c • a) (d • b) := by
      rw [profile_pairing_smul_smul]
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

theorem exists_weight_rescaling_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U radius3 US zc : ℝ} {Q : ℕ} [NeZero Q],
    ParameterSet h η β r k₀ → ScaleConditions2 c Θ w sc h η β r Φ k₀ z lo U radius3 US zc 0 0 0 0 0 →
    radius3 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q ((averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η),
      ∃ vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q ((normalizedWeight h η β r k₀ x).toBoundedStep h η),
        ControlledApprox (StructuralData.smul (shiftedLevelCount β r : ℝ≥0) (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData))
          (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily)
          ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) := by
  refine ⟨3, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U radius3 US zc Q _ hN hR hlo hLogQLeUS J
  have vanishingFamily : ∀ x : GridParameters Φ β r, w.VanishingWeights sc Q ((normalizedWeight h η β r k₀ x).toBoundedStep h η) := fun x =>
    Classical.choice ((hR.exists_good_modulus _ (normalized_weight_within_bounds hN x)).1 Q hlo hLogQLeUS)
  refine ⟨vanishingFamily, fun X hX => ?_⟩
  set ρ : ℝ≥0 := (shiftedLevelCount β r : ℝ≥0) with hRhoDef
  set branchWeight : GridParameters Φ β r → ℝ≥0 := fun x => ((segmentDegree β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + (2 * r : ℝ≥0) with hcx
  have hX' : Uniform2 fun o (x : GridParameters Φ β r) => (fun x o => X o x) x o := hX
  obtain ⟨hu, hI⟩ := nondegenerate_family_iff.1 hX'
  have hSmulY : (StructuralData.smul ρ (StructuralData.stack fun x => (J x).toRationalApproximantFamily.toStructuralData)).Y X =
      coneSum Finset.univ fun x => ρ • (J x).Y fun o => X o x := by
    show ρ • coneSum _ _ = _
    rw [DigitPartitionGeometry.smul_box_sum]
    rfl
  have hWeightedY : (GradedFlag.weightedStackFamily (2 * r : ℝ≥0) vanishingFamily).Y X = coneSum Finset.univ fun x => branchWeight x • (vanishingFamily x).Y fun o => X o x := rfl
  rw [hSmulY, hWeightedY]
  have hfx : ∀ (x : GridParameters Φ β r) (t : ℝ≥0) (y : w.A.M.F), Invariant2 (fun o => X o x) y → y.mean2 = 0 →
      Invariant2 (fun o => X o x) (t • y) ∧ (t • y).mean2 = 0 := fun x t y hy hm =>
    ⟨(stabilizer_fixed_closed_subcone _).1.smul t _ hy, by rw [Filtration2.degree_smul, hm, mul_zero]⟩
  obtain ⟨hd, -, -⟩ := independent_boxSum_identities w.A hI (x := fun x => ρ • (J x).Y fun o => X o x)
    (x' := fun x => branchWeight x • (vanishingFamily x).Y fun o => X o x)
    (fun x => hfx x ρ _ ((J x).fix _ (hu x)) ((J x).mean _ (hu x)))
    (fun x => hfx x (branchWeight x) _ ((vanishingFamily x).fix _ (hu x)) ((vanishingFamily x).mean _ (hu x)))
  set E : ℝ := 100 * sc.e * sc.T with hE
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hENonneg : 0 ≤ E := by have := sc.tPowInvPos; positivity
  have hRhoNonneg : (0 : ℝ) ≤ ρ := ρ.2
  have hLeRho : ∀ x, (branchWeight x : ℝ) ≤ ρ := by
    intro x
    have hle : branchWeight x ≤ ρ := by
      rw [hcx, hRhoDef]
      dsimp only
      unfold shiftedLevelCount
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      gcongr
      exact_mod_cast Nat.sub_le _ _
    exact_mod_cast hle
  have hTermDist : ∀ x, dist (ρ • (J x).Y fun o => X o x) (branchWeight x • (vanishingFamily x).Y fun o => X o x) ≤ 2 * ρ * Real.sqrt E := by
    intro x
    have hrel : ρ • (averagedExcessFamily (β := β) h η k₀ x).toBoundedStep h η = branchWeight x • (normalizedWeight h η β r k₀ x).toBoundedStep h η := by
      rw [← to_bounded_step_smul, ← to_bounded_step_smul, smul_normalized_weight_eq_wide_weight hN x]
    refine (dist_smul_le_of_smul_profiles_eq (J x) (vanishingFamily x) ρ (branchWeight x) hrel (hu x)).trans ?_
    have := hLeRho x
    have := Real.sqrt_nonneg E
    nlinarith
  have hsum : ∑ x, dist (ρ • (J x).Y fun o => X o x) (branchWeight x • (vanishingFamily x).Y fun o => X o x) ^ 2 ≤
      (Fintype.card (GridParameters Φ β r) : ℝ) * (2 * ρ * Real.sqrt E) ^ 2 := by
    have : ∀ x ∈ (Finset.univ : Finset (GridParameters Φ β r)),
        dist (ρ • (J x).Y fun o => X o x) (branchWeight x • (vanishingFamily x).Y fun o => X o x) ^ 2 ≤ (2 * ρ * Real.sqrt E) ^ 2 :=
      fun x _ => pow_le_pow_left₀ dist_nonneg (hTermDist x) 2
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have he : sc.e ≤ (sc.T ^ 3)⁻¹ := by exact_mod_cast hR.env.power_bound
  have hTPos : 0 < sc.T := by linarith
  have hELe : E ≤ 100 / sc.T ^ 2 := by
    rw [hE]
    have h1 : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he hTPos.le
    have h2 : (sc.T ^ 3)⁻¹ * sc.T = 1 / sc.T ^ 2 := by field_simp
    rw [h2] at h1
    have : 100 * sc.e * sc.T = 100 * (sc.e * sc.T) := by ring
    rw [this, div_eq_mul_one_div 100]
    linarith
  have hSqrtELe : Real.sqrt E ≤ 10 / sc.T := by
    rw [Real.sqrt_le_left (by positivity)]
    calc E ≤ 100 / sc.T ^ 2 := hELe
      _ = (10 / sc.T) ^ 2 := by ring
  set t := sc.T ^ (1 / 3 : ℝ) with ht
  have htPos : 0 < t := Real.rpow_pos_of_pos hTPos _
  have hTCube : t ^ 3 = sc.T := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hTwentyLeT : 20 ≤ t := by
    by_contra hlt
    push Not at hlt
    have : t ^ 3 < 20 ^ 3 := pow_lt_pow_left₀ hlt htPos.le (by norm_num)
    have h2 : (20 : ℝ) ^ 3 ≤ 10 ^ 5000 :=
      (show (20 : ℝ) ^ 3 ≤ 10 ^ 4 by norm_num).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h1 : (20 : ℝ) ^ 3 ≤ sc.T := h2.trans hR.env.prime_power_scale_of_bounds.1
    linarith
  have hLowDigitSum : PrimePowerApproximation.lowDigitSum sc 1 = t⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [ht, ← Real.rpow_neg hTPos.le]
    norm_num
  have hTwoSqrtLe : 2 * Real.sqrt E ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
    rw [hLowDigitSum]
    have h1 : 2 * Real.sqrt E ≤ 20 / sc.T := by
      have : (20 : ℝ) / sc.T = 2 * (10 / sc.T) := by ring
      linarith
    refine h1.trans ?_
    rw [← hTCube, div_le_iff₀ (by positivity)]
    have e : t⁻¹ * t ^ 3 = t ^ 2 := by field_simp
    rw [e]
    nlinarith
  have hCardNonneg : (0 : ℝ) ≤ Fintype.card (GridParameters Φ β r) := by positivity
  have hfin : dist (coneSum Finset.univ fun x => ρ • (J x).Y fun o => X o x)
      (coneSum Finset.univ fun x => branchWeight x • (vanishingFamily x).Y fun o => X o x) ^ 2 ≤
      ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) ^ 2 := by
    rw [hd]
    refine hsum.trans ?_
    have hρr : (ρ : ℝ) = shiftedLevelCount β r := by simp [hRhoDef]
    have hk : (2 * ρ * Real.sqrt E) ^ 2 ≤ ((ρ : ℝ) * PrimePowerApproximation.lowDigitSum sc 1) ^ 2 := by
      have : 0 ≤ 2 * (ρ : ℝ) * Real.sqrt E := by positivity
      refine pow_le_pow_left₀ this ?_ 2
      nlinarith
    have e : ((shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r))) ^ 2 =
        (Fintype.card (GridParameters Φ β r) : ℝ) * ((ρ : ℝ) * PrimePowerApproximation.lowDigitSum sc 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hCardNonneg, hρr]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hk hCardNonneg
  have hr0 : 0 ≤ (shiftedLevelCount β r : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 * Real.sqrt (Fintype.card (GridParameters Φ β r)) := by
    have : 0 ≤ PrimePowerApproximation.lowDigitSum sc 1 := by rw [hLowDigitSum]; positivity
    positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hr0 (by norm_num)).1 hfin

end ZetaTheory.SieveParams.WeightRescalingTransfer
