/- Reading edition
Proves eventual linear domination of 2|B|·log x and small power inequalities, then
chooses scale data for large x with T a power of x, derived tolerances, field scale
hypotheses, and witness bounds at every grid point in range. Warning:
`tau_eq_toReal_extendedTau` is a pure power identity. No tau appears in it.
-/

module

public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.I.IntegerGridProfiles
public import P.ZeroEstimates.M.MainHypothesesToUnboundedLimitData
public import P.ZeroEstimates.F.FromIntervalToBandApproximants
public import P.ZeroEstimates.G.GaloisConjugateResidueFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.ZeroEstimates.D.DyadicPrimeWeightingExistence
public import P.ZeroEstimates.B.BoxEstimatesAssembly

@[expose] public section

namespace ZetaTheory.ParameterEstimates.ScaleChoice

open ZeroEstimates ZeroEstimates.Field.Quantitative2

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace ScaleChoiceLemmas

theorem eventually_two_abs_mul_log_le (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem pow_mono {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem tau_eq_toReal_extendedTau (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem mul_le_pow_add_two {T x v : ℝ} (hT : 1 ≤ T) (hXLeT : x ≤ T) (a : ℕ) (hWitness : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left hXLeT (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (hWitness.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end ScaleChoiceLemmas

theorem exists_scale_hypotheses (w₀ : Setup2 L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : Setup2 L) (sc : InfiniteDepthScaling) (h : ℝ),
      w.toLocalExpansionData = w₀.toLocalExpansionData ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → FieldScaleHypotheses w c B x sc h') ∧
      ∀ g : ExtendedGridPoint, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.HasWitnessAtScale c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have hOneLeD : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, hCmEq⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨auxExponent, hAuxExponentEq⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = auxExponent + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have hOneLeW : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have hScaledSumLeAux : (W + c) * 20 ≤ auxExponent := by rw [hAuxExponentEq]; exact le_add_right le_rfl
  have hProductLeAux : W * c ≤ auxExponent := by rw [hAuxExponentEq]; exact le_add_left le_rfl
  have hWLeAux : W ≤ auxExponent := (by omega : W ≤ (W + c) * 20).trans hScaledSumLeAux
  have hLE : auxExponent ≤ E := by rw [hE]; exact le_add_right le_rfl
  have hWLeE : W ≤ E := hWLeAux.trans hLE
  have hDegreeProductLeA : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, hBPrime, hCProperty⟩ := exists_prime_weighting_vanishing_lift L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨logScale4, mZero, hScaleBound27, hWitnessProperty⟩ := w₀.toLocalExpansionData.exists_boxEstimates_large C
  let w₁ : Setup2 L := { w₀ with supportedSet := logScale4, m0 := mZero, growthBound4 := hWitnessProperty }
  have hw₁ : C ≤ w₁.supportedSet := hScaleBound27
  obtain ⟨logCoeff, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLogCoeffNonneg : 0 ≤ logCoeff := by rw [hBt]; positivity
  refine ⟨logCoeff, ?_⟩
  filter_upwards [hCProperty w₁ hw₁, ScaleChoiceLemmas.eventually_two_abs_mul_log_le logCoeff, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.supportedSet ^ 10) (Real.log 2))] with x hx hLogBound hXLarge2 hLogXLower
  have hHundredLeX : (100 : ℝ) ≤ x := (le_max_left _ _).trans hXLarge2
  have hxC : C ≤ x := (le_max_right _ _).trans hXLarge2
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hParamPowTenLeLogX : w₁.supportedSet ^ 10 ≤ Real.log x := (le_max_left _ _).trans hLogXLower
  have hLogTwoLeLogX : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans hLogXLower
  have hLogXNonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have hXLeT : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have hOneLeT : 1 ≤ T := hx1.trans hXLeT
  have hTPos : 0 < T := by linarith
  have hHundredLeT : 100 ≤ T := hHundredLeX.trans hXLeT
  have hXSqLeT : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hZetaNonneg : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos hTPos _).le
  have hZetaLower : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have hThreeDPos : (0 : ℝ) < 3 * d := by positivity
    have hProductLeU : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ hThreeDPos]; exact_mod_cast hDegreeProductLeA
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hProductLeU)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, hParamEq, -, hLoBound, hHiBound, hMidBound, hComparison, hΛ⟩ := hx ζ hZetaLower hζ1
  rw [Real.rpow_natCast] at hLoBound
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have hPowELeExtended : T ^ E ≤ T ^ (E + 3 * d * cm) := ScaleChoiceLemmas.pow_mono hOneLeT (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := hPowELeExtended.trans (le_mul_of_one_le_right (pow_pos hTPos _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := hLoBound
  have hYLower3 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC hPowELeExtended (pow_pos hTPos _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := hLoBound
  have hOneLeY : (1 : ℝ) ≤ Y := (one_le_pow₀ hOneLeT).trans hYE
  have hYPos : (0 : ℝ) < Y := by linarith
  have hPowAuxLeLambda : T ^ auxExponent ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ auxExponent := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ auxExponent), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hTPos.ne'), one_mul]
    calc T ^ auxExponent = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ hBPrime.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYLower3 (pow_nonneg hZetaNonneg _)) hBPrime.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ hTPos (by simpa using ScaleChoiceLemmas.pow_mono hOneLeT (by omega : 1 ≤ c))
  have hLogTwoYBound : Real.log (2 * (Y : ℝ)) ≤ logCoeff * Real.log x := by
    rw [Real.log_mul (by norm_num) hYPos.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log hYPos hHiBound
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hLogXNonneg
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) hLogXNonneg
    have h4 : logCoeff * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have hCeilXMulLogTwoYLeT : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have hLogTwoY : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (logCoeff * Real.log x) :=
          mul_le_mul hn hLogTwoYBound hLogTwoY (by linarith)
      _ = x * (2 * |logCoeff| * Real.log x) := by rw [abs_of_nonneg hLogCoeffNonneg]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left hLogBound hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := hXSqLeT
  let sc : InfiniteDepthScaling :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, bounded2 := hComparison, one_le_n := Nat.ceil_pos.2 hx0, depthBound2 := hCeilXMulLogTwoYLeT, hundred_le_T := hHundredLeT,
      threshold_le_half := by simpa using ScaleChoiceLemmas.pow_mono hOneLeT hOneLeW, tPowInvPos := inv_pos.2 (pow_pos hTPos c), power_bound := hce,
      tauPos := pow_pos (div_pos (inv_pos.2 (pow_pos hTPos c)) hTPos) 4, tauBound2 := le_rfl,
      lambdaLe := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (ScaleChoiceLemmas.pow_mono hOneLeT hScaledSumLeAux).trans hPowAuxLeLambda }
  have hVTpowLeTW : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 hVUpper k hk
    have hNz2 : 0 ≤ v := (pow_pos hTPos a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg hNz2 hTPos.le) (ScaleChoiceLemmas.mul_le_pow_add_two hOneLeT hXLeT a hVUpper) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := ScaleChoiceLemmas.pow_mono hOneLeT (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have hScaledInvVBound : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [ScaleChoiceLemmas.tau_eq_toReal_extendedTau]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hHundredLeT hTPos.le) (pow_pos hTPos _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := ScaleChoiceLemmas.pow_mono hOneLeT (by omega)
        _ ≤ v := hv1
    have hNz2 : 0 < v := lt_of_lt_of_le (pow_pos hTPos a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ hNz2, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hTPos _)]
    linarith
  have hInvVBound : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := hScaledInvVBound v hv1
    have hNz2 : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos hTPos a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have hZetaLeInvPow : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos hTPos k) (ScaleChoiceLemmas.pow_mono hOneLeT hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have hInvPowProperty : ∀ k : ℕ, k ≤ cm → w'.HasVanishingLift ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact Setup2.HasVanishingLift.mono w' (hZetaLeInvPow k hk) hMidBound
  have hNewParamPowTenLeLogX : w'.supportedSet ^ 10 ≤ Real.log x := by rw [hParamEq]; exact hParamPowTenLeLogX
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ hOneLeT, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' hLower hAux
    have hLevel15 := hVTpowLeTW h' hLower hAux c (by omega)
    exact
      { hundred_le_T := le_of_eq hT.symm
        n_eq := rfl
        power_bound := le_rfl
        hLowScale := hInvVBound h' hLower
        hTauBound4 := hScaledInvVBound h' hLower
        hPowLeH := (ScaleChoiceLemmas.pow_mono hOneLeT (by omega : c ≤ a)).trans hLower
        lamLower := hLevel15.trans ((ScaleChoiceLemmas.pow_mono hOneLeT hWLeE).trans hYE)
        lambdaLe := hLevel15.trans ((ScaleChoiceLemmas.pow_mono hOneLeT hWLeAux).trans hPowAuxLeLambda)
        lowerBound4 := hlo
        thin := Setup2.HasVanishingLift.has_uniform_box_bound w' (hInvPowProperty c (by omega))
        tauLe := le_rfl
        hLogBound18 := hLogTwoYBound
        scaleCondition := hLevel15
        lambdaLower := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (ScaleChoiceLemmas.pow_mono hOneLeT hProductLeAux).trans hPowAuxLeLambda
        hActive2 := hInvPowProperty c (by omega)
        scale_le_S := hNewParamPowTenLeLogX }
  · intro g hg1 hg2 hK hProductLeU
    have hLevel15 := hVTpowLeTW g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, hProductLeU, (ScaleChoiceLemmas.pow_mono hOneLeT (by omega : c' ≤ a)).trans hg1,
        hLevel15.trans ((ScaleChoiceLemmas.pow_mono hOneLeT hWLeE).trans hYE),
        hLevel15.trans ((ScaleChoiceLemmas.pow_mono hOneLeT hWLeAux).trans hPowAuxLeLambda), hlo,
        Setup2.HasVanishingLift.has_uniform_box_bound w' (hInvPowProperty c' (by omega)), le_rfl⟩, hInvPowProperty c' (by omega), ?_⟩,
      hLevel15, hInvVBound g.β hg1⟩
    calc w'.supportedSet ^ 10 ≤ Real.log x := hNewParamPowTenLeLogX
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := hXLeT

end ZetaTheory.ParameterEstimates.ScaleChoice
