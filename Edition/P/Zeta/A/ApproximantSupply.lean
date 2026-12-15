/- Reading edition
Proves power bounds, existence of a small prime, weakening of regularity, and existence of
box approximants and good approximants, packaging them as a good-modulus property.
-/

module

public import P.Zeta.T.TieredSupplyProfiles
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BandApproximantsToVanishingWeights
public import P.Zeta.P.PrimeWindowBandApproximation
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem pow_le_rpow_inv2 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem exists_small_prime {T η ε : ℝ} {kl logTwoSteps : ℕ} (hT : 100 ≤ T) (hη : 0 < η) (eta_le_one_div_fifty : η ≤ 1 / 10)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (hKTwoLower : logTwoSteps = ⌈Real.log 2 / η⌉₊) (hkLeLam : kl = ⌈Real.log ε⁻¹ / η⌉₊) :
    ∃ q₀ : ℕ, q₀.Prime ∧ (q₀ : ℝ) ≤ 10 / ε ∧ Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ q₀ * (1 - 1 / T) := by
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hOneLeInvEps : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 (by linarith)
  have hLogInvNonneg : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hOneLeInvEps
  have h1 : (logTwoSteps : ℝ) * η < Real.log 2 + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg hLogTwoNonneg hη.le)
    rw [← hKTwoLower] at hc
    calc (logTwoSteps : ℝ) * η < (Real.log 2 / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log 2 + η := by field_simp
  have h2 : (kl : ℝ) * η < Real.log ε⁻¹ + η := by
    have hc := Nat.ceil_lt_add_one (div_nonneg hLogInvNonneg hη.le)
    rw [← hkLeLam] at hc
    calc (kl : ℝ) * η < (Real.log ε⁻¹ / η + 1) * η := mul_lt_mul_of_pos_right hc hη
      _ = Real.log ε⁻¹ + η := by field_simp
  have hsum : ((kl + logTwoSteps : ℕ) : ℝ) * η < Real.log ε⁻¹ + Real.log 2 + 2 * η := by
    push_cast
    linarith
  have hExpLe : Real.exp (2 * η) ≤ 1.24 := by
    have hx : |2 * η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    have h := Real.abs_exp_sub_one_sub_id_le hx
    rw [abs_le] at h
    nlinarith
  have hE : Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := by
    calc Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 2 * η) :=
          Real.exp_le_exp.2 hsum.le
      _ = ε⁻¹ * 2 * Real.exp (2 * η) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * 1.24 := by gcongr
  have hn₀ : ⌈3 / ε⌉₊ ≠ 0 := (Nat.ceil_pos.2 (by positivity)).ne'
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈3 / ε⌉₊ hn₀
  have hp3 : 3 / ε ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast hlt.le)
  have hpLe : (p : ℝ) ≤ 10 / ε := by
    have hp2 : (p : ℝ) ≤ 2 * (⌈3 / ε⌉₊ : ℕ) := by exact_mod_cast hle
    have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 3 / ε)
    have hFortyLe : 40 ≤ 4 / ε := by
      rw [le_div_iff₀ hε]
      linarith
    have hSplit : (10 : ℝ) / ε = 2 * (3 / ε) + 4 / ε := by ring
    linarith
  refine ⟨p, hp, hpLe, ?_⟩
  have hT' : (0.99 : ℝ) ≤ 1 - 1 / T := by
    have : 1 / T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hInvEpsPos := inv_pos.2 hε
  calc Real.exp (((kl + logTwoSteps : ℕ) : ℝ) * η) ≤ ε⁻¹ * 2 * 1.24 := hE
    _ ≤ 3 / ε * 0.99 := by
        rw [div_eq_mul_inv]
        nlinarith
    _ ≤ p * (1 - 1 / T) := mul_le_mul hp3 hT' (by norm_num) (by positivity)

theorem regularity_mono {c c' : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c sc g) (hG : (g.β * sc.T) ^ c ≤ sc.G)
    (hc : c' ≤ c) : ScaleConditions2 c' sc g ∧ (g.β * sc.T) ^ c' ≤ sc.G := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  obtain ⟨⟨he, hτ⟩, hW⟩ := hR
  obtain ⟨-, -, hBetaLower4, -, -, -, -, -⟩ := id hW
  have hOneLeBeta3 : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hBetaLower4
  have hOneLeBetaT6 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  refine ⟨⟨⟨he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 hc)), hτ⟩, GridParameters.antitone_exponent2 hW hOneLeT5 hc⟩,
    (pow_le_pow_right₀ hOneLeBetaT6 hc).trans hG⟩

theorem exists_good_approximant (hH : ZeroEstimates.BandApproximantExists) : ∃ baseConst3 : ℕ, ∀ c : ℕ, baseConst3 ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ (ε : ℝ) (i₀ kl logTwoSteps m : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → 10 / ε ≤ sc.T → kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K →
      logTwoSteps = ⌈Real.log 2 / g.η⌉₊ → kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ a : ℕ → ℝ → ℝ≥0, ZeroEstimates.IsDecreasingProfile m a → g.IsBandConstant a → (∀ j μ, a j μ ≤ 1) →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i) →
      ∃ ζ : CellStableFamily w sc q a, PrimePowerApproximation.CellApproximationBounds ζ := by
  obtain ⟨baseConst3, hC⟩ := ZetaTheory.SelectedCoordinatePairs.exists_good_prime_window_approx hH
  refine ⟨baseConst3, fun c hc w sc g hR hG ε i₀ kl logTwoSteps m hε hε' hη hTAux14 hkRatioAux hK hKTwoLower hkLeLam hm q _ hq hlq a ha haAux hProfile2 hAdmissible22 =>
    ?_⟩
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  obtain ⟨hR', hG'⟩ := regularity_mono hR hG hc
  obtain ⟨q₀, hq₀, hqBound, hqSpec⟩ := exists_small_prime sc.hundred_le_T g.etaPos hη hε hε' hKTwoLower hkLeLam
  have hLK : i₀ - kl + (kl + logTwoSteps) = i₀ + logTwoSteps := by omega
  refine hC w sc g hR' hG' q₀ hq₀ (hqBound.trans hTAux14) (i₀ - kl) (kl + logTwoSteps) (by omega) hqSpec a m hm ha hProfile2 haAux
    (by rw [hLK]; exact hAdmissible22) q ?_ hlq
  calc (q₀ : ℝ) ^ m * sc.T ^ baseConst3 ≤ (10 / ε) ^ m * sc.T ^ c :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hqBound m) (pow_le_pow_right₀ hOneLeT5 hc) (by positivity)
          (by positivity)
    _ ≤ q := hq

theorem exists_box_approx (hH : ZeroEstimates.BandApproximantExists) (a : ℕ) : ∃ cF : ℕ, ∀ c : ℕ, cF ≤ c →
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ a)⁻¹ → g.β⁻¹ ≤ sc.τ → sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) →
    ∀ m : ℕ, m ≤ sc.n → ∀ b : ℕ → ℝ → ℝ≥0, ZeroEstimates.IsDecreasingProfile m b → g.IsBandConstant b → (∀ j μ, b j μ ≤ 1) →
    ∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.VanishingWeights sc Q b) := by
  obtain ⟨cF, hF⟩ := ZetaTheory.WeightedStepFiberCompatibility.GridBandApproximation.vanishing_weights_of_band_approximants hH a
  refine ⟨cF, fun c hc w sc g hW hG he hτ hMeasurable2 m hm b hb hProfile2 hb1 Q _ hLogQ hQLe => ?_⟩
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  obtain ⟨-, -, hBetaLower4, -, -, -, -, -⟩ := id hW
  have hOneLeBeta3 : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hBetaLower4
  have hOneLeBetaT6 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  have hW' : GridParameters cF sc g sc.T := GridParameters.antitone_exponent2 hW hOneLeT5 hc
  have hG' : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaT6 hc).trans hG
  obtain ⟨hBaseCoordNeZero, hbBound, hbCoord, hOneLe⟩ := id hb
  have hBAdmissible : ZeroEstimates.IsDecreasingProfile sc.n b := ⟨hBaseCoordNeZero, hbBound, hbCoord, fun j hj => hOneLe j (hm.trans hj)⟩
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne Q))
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P hP).2
  have hYPowLeQ : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q := by
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT6 hc) (pow_nonneg hY _)
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := hMeasurable2
      _ ≤ Real.exp (Real.log Q) := Real.exp_le_exp.2 hLogQ
      _ = Q := Real.exp_log hQPos
  have hLogQLeT : Real.log Q ≤ sc.T := by
    refine hQLe.trans ?_
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
      _ = sc.T := Real.rpow_one _
  exact hF w sc g hW' hG' he hτ b Q hBAdmissible hProfile2 hb1 hYPowLeQ hLogQLeT

def IsGoodModulus (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (i₀ kl logTwoSteps m q : ℕ) [NeZero q] : Prop :=
  ∀ a : ℕ → ℝ → ℝ≥0, ZeroEstimates.IsDecreasingProfile m a → g.IsBandConstant a → (∀ j μ, a j μ ≤ 1) →
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + logTwoSteps), μ ∈ g.schemeTensor i) →
    (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
      Nonempty (w.VanishingWeights sc Q a)) ∧ ∃ ζ : CellStableFamily w sc q a, PrimePowerApproximation.CellApproximationBounds ζ

theorem isGoodModulus_of_bounds (hH : ZeroEstimates.BandApproximantExists) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c₀ sc g → GridParameters c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    sc.e = (sc.T ^ ce)⁻¹ → PrimePowerApproximation.isAdmissible2 sc →
    ∀ (Θ ε : ℝ) (i₀ kl logTwoSteps m : ℕ), 100 ≤ Θ → Θ ^ c ≤ sc.T → sc.n * Real.log sc.Y ≤ Θ → 0 < ε → ε ≤ 1 / 10 →
      ε⁻¹ ≤ Θ → g.η ≤ 1 / 10 → kl ≤ i₀ → i₀ + logTwoSteps ≤ g.K → logTwoSteps = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ → m ≤ sc.n →
    ∀ (q : ℕ) [NeZero q], (10 / ε) ^ m * sc.T ^ c ≤ q → Real.log q ≤ sc.T / 4 → IsGoodModulus w sc g i₀ kl logTwoSteps m q := by
  obtain ⟨baseConst3, hC⟩ := exists_good_approximant hH
  refine ⟨baseConst3, fun ce _ => ?_⟩
  obtain ⟨cF, hF⟩ := exists_box_approx hH ce
  refine ⟨max (max baseConst3 cF) 4000, fun c hc w sc g hR hW hG he hScaleOk Θ ε i₀ kl logTwoSteps m hΘ hThetaLeT hNormY hε hε' hInvEpsLe hη hkRatioAux hK
    hKTwoLower hkLeLam hm q _ hq hlq => ?_⟩
  intro b hb hProfile2 hb1 hAdmissible22
  have hAuxLeC : baseConst3 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hcF : cF ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hCLarge : 4000 ≤ c := le_trans (le_max_right _ _) hc
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  obtain ⟨-, -, hBetaLower4, hlo, -, -, -, -⟩ := id hW
  have hOneLeBeta3 : 1 ≤ g.β := (one_le_pow₀ hOneLeT5).trans hBetaLower4
  have hOneLeBetaT6 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta3 hOneLeT5
  obtain ⟨P, hP⟩ :=
    Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hLoLeY : sc.lo ≤ sc.Y := ((sc.bounded2 P hP).1).trans (sc.bounded2 P hP).2
  have hOneLeY : 1 ≤ sc.Y := ((one_le_pow₀ hOneLeBetaT6).trans hlo).trans hLoLeY
  have hYPos : 0 < sc.Y := by linarith
  have hn1 : 1 ≤ sc.n := sc.one_le_n
  have hThetaSqLe : Θ ^ 2 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h := pow_le_rpow_inv2 (j := 2) (r := 2000) (by linarith : (1 : ℝ) ≤ Θ) hThetaLeT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hYPowLeExp : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (Real.log (sc.Y ^ sc.n)) := (Real.exp_log (pow_pos hYPos _)).symm
      _ = Real.exp (sc.n * Real.log sc.Y) := by rw [Real.log_pow]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hNormY
  have hMeasurable2 : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := by
    have h1 : (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n := (hlo.trans hLoLeY).trans (le_self_pow₀ hOneLeY (by omega))
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ Real.exp Θ * Real.exp Θ :=
          mul_le_mul hYPowLeExp (h1.trans hYPowLeExp) (by positivity) (by positivity)
      _ = Real.exp (2 * Θ) := by
          rw [← Real.exp_add]
          congr 1
          ring
      _ ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_le_exp.2 (by nlinarith)
  have hTAux14 : 10 / ε ≤ sc.T := by
    have h1 : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]
      linarith
    have h2 : sc.T ^ (1 / 2000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
        _ = sc.T := Real.rpow_one _
    nlinarith
  have hBetaTPowLeG : (g.β * sc.T) ^ baseConst3 ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaT6 hAuxLeC).trans hG
  have hqLower : (10 / ε) ^ m * sc.T ^ baseConst3 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 hAuxLeC) (by positivity)) hq
  exact ⟨hF c hcF w sc g hW hG he hR.1.2 hMeasurable2 m hm b hb hProfile2 hb1,
    hC baseConst3 le_rfl w sc g hR hBetaTPowLeG ε i₀ kl logTwoSteps m hε hε' hη hTAux14 hkRatioAux hK hKTwoLower hkLeLam hm q hqLower hlq b hb hProfile2 hb1 hAdmissible22⟩

end ZetaTheory.BlockIndex3.Supply
