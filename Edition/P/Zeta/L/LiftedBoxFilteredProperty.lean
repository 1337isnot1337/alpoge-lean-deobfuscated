/- Reading edition
Under a band approximant hypothesis and explicit size constraints on e, q and the
parameters, shows that a scaled node-dependent family satisfies the shifted filtration
property for each allowed node.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.N.NodeFilterFamilies
public import P.Zeta.F.FilteredShiftedRadiusMonotone
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.LiftedBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.DefectVanishesOn ZetaTheory.ProjectiveLineShells

theorem lifted_family_filtered (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ degree11 : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroEstimates.crossEnergy sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.VanishingWeights sc q (a φ),
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet degree11 𝓔 N →
      (N : ℝ) * (degree11 : ℝ) ^ m * ((κ : ℝ) * m) ^ degree11 * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : IntegralProjectivePoint, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : CoordIndex2 κ m => 2 ^ e) v 0 (GradedFlag.weightedStackFamily (Q := fun _ : CoordIndex2 κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (twoFifths h : ℝ)) (PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨0, fun ce _ degree11 => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS e q _ he1 hEAux hq hlq a ha J₀ 𝓔 hFamilyProperty hN v hWitness
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hThetaCubeLeTRpow : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hThetaPowLeT : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta hc).trans hS.hThetaPowBound
    have hr := Real.rpow_le_rpow (by positivity) hThetaPowLeT (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.hmLeTheta2
  have hκ : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
  have hSomeAbsLeTwo : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases hWitness with hWitness | hWitness | hWitness <;> rw [hWitness] at hu <;> simp at hu <;> subst hu <;> norm_num
  have hVWeightLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [nodeWeight]
    | some _ => simp [nodeWeight]; norm_num
  have hρ : ((nodeWeight v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.theta_ge_hundred]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.theta_ge_hundred]
      linarith [hS.theta_ge_hundred]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hOneLeY : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_Y]
  have hHPos : 0 < h := hS.hh
  have hOneLeHT : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.hundred_le_T])
    have h2 : sc.T ^ c ≤ h := hS.scale9.hPowLeH
    nlinarith [sc.hundred_le_T]
  have hTenHLeY : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hOneLeHT (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.scale9.lamLower
    have h3 : sc.lo ≤ sc.Y := sc.lo_le_Y
    nlinarith [sc.hundred_le_T]
  have hYPowThreeNLeTwoPow : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.one_le_n
  have hYPowMulTenHLeTwoPow : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have hYLePow : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ hOneLeY (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact hTenHLeY.trans hYLePow
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := hYPowThreeNLeTwoPow
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.scale9.tauLower
  have hQ' : ∀ α : CoordIndex2 κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : CoordIndex2 κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ hYPowMulTenHLeTwoPow (by positivity) sc.tauPos.le
  have hLogQSumBound : ∀ α : CoordIndex2 κ m, Real.log (((fun _ : CoordIndex2 κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : CoordIndex2 κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg hTPos.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have hCastKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.theta_ge_hundred]
      linarith
    linarith
  have hE := GradedFlag.pushed_family_witt_filtered (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.prime_power_scale_of_bounds v hSomeAbsLeTwo 0 (nodeWeight v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' hLogQSumBound hnm
  refine ZetaTheory.SieveParams.FilteredShiftedMono.filteredShifted_mono_radius hE ?_
  have hϖ : (0 : ℝ) < (twoFifths h : ℝ) := by
    simp only [twoFifths, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have hOneLeKappaReal : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.hKeyEq]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (twoFifths h : ℝ) * sc.G ^ 2 ≤ (⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(twoFifths h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ZetaTheory.Base.LiftedBox
