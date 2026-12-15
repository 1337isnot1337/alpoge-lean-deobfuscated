/- Reading edition
Defines a sharpened scale configuration with error ((4T)⁶)⁻¹, proves simple power
inequalities, and constructs a common configuration and modulus supporting both original
and rescaled vanishing-weight families.
-/

module
public import P.Zeta.P.ProductCompatibilityRescaling
public import P.ZeroEstimates.V.VanishingWeightsWithWiderScale
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling.CommonSupportConstruction

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private def sharpenScale (sc : InfiniteDepthScaling) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (by linarith [sc.hundred_le_T])
  hundred_le_T := by linarith [sc.hundred_le_T]
  threshold_le_half := hG
  tPowInvPos := by have := sc.hundred_le_T; positivity
  power_bound := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.hundred_le_T]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  tauPos := sc.tauPos
  tauBound2 := hτ
  lambdaLe := by
    have hGNonneg : 0 ≤ sc.G := by linarith [sc.hundred_le_T, sc.threshold_le_half]
    refine le_trans (pow_le_pow_left₀ (by have := sc.hundred_le_T; positivity) ?_ 20) sc.lambdaLe
    exact div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos he

private theorem wide_scale_parameters_of_pow_le {c j : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {T'' : ℝ} (hW : GridParameters c sc g sc.T)
    (hTLe19 : sc.T ≤ T'') (hPowerBound15 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    GridParameters j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, hWSpec, h7, hWTail⟩ := hW
  have hTPos4 : 0 < T'' := by linarith [sc.hundred_le_T]
  refine ⟨h1.trans hTLe19, h2.trans hTLe19, hPowerBound15.trans h3, hb.trans h4, hb.trans h5, hWSpec, fun P hP => ?_, hWTail⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) hPowerBound15
  gcongr

private theorem pow_four_dominates {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem exists_common_support (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      ProductCompatibility k (rescaleWithAdjustedGrowth sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (rescaleWithAdjustedGrowth sc k hG he).T / 2 →
      ∀ (J : w.VanishingWeights sc Q a) (J₀ : w.VanishingWeights (rescaleWithAdjustedGrowth sc k hG he) Q₀ a),
      ∃ (S : InfiniteDepthScaling) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.VanishingWeights S Q₂ a) ∧ (∃ J' : w.VanishingWeights S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.VanishingWeights S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := exists_vanishing_weights_wide hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ hLevelSet hG he _ Q _ hLogQ Q₀ _ hLogQZero J J₀
  obtain ⟨⟨⟨hec, hInvBetaLeTau⟩, hW⟩, hGAux, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := hLevelSet
  have hT := sc.hundred_le_T
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hTPos4 : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hW.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have hFourTPowLe : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have hTPowLeTC : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ hOneLeT hj
  have hBetaTPowLeC : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ hOneLeBetaT hj
  have hPowLe : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (hFourTPowLe 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ hOneLeT (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have hPowLeC : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := hPowLe.trans (hBetaTPowLeC _ (by omega))
  have hPowerBound15 : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (hFourTPowLe _).trans (hTPowLeTC _ (by omega))
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos4]; linarith)
  have hTauLe : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.tPowInvPos.le hTPos4.le) (h1.trans he1) (by norm_num)
    exact sc.tauBound2.trans (h2.trans (h1.trans hec))
  have hInvPowLe : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have hELe : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.tPowInvPos]
  have hTauLeFour : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have hInvPowEq2 : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [hInvPowEq2]
    exact hTauLe.trans (inv_anti₀ (by positivity) ((hFourTPowLe 28).trans (hTPowLeTC _ (by omega))))
  have hFourTLeG : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have hOneLeG : 1 ≤ sc.G := by linarith
    refine max_le hFourTLeG ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeG (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have hExpFour : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have hQPos9 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log hQPos9]
    exact Real.exp_le_exp.2 (by linarith)
  have hQ0Le : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have hQPos9 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log hQPos9]
    exact Real.exp_le_exp.2 (hLogQZero.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have hOneLeLo : 1 ≤ sc.lo := (one_le_pow₀ hOneLeBetaT).trans hW.2.2.2.1
  have hOneLeY : 1 ≤ sc.Y := hOneLeLo.trans sc.lo_le_Y
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_n
  have hLogYNonneg : 0 ≤ Real.log sc.Y := Real.log_nonneg hOneLeY
  have hLogYLeT : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left hLogYNonneg hn1) sc.depthBound2
  have hYLeExp : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 hLogYLeT
  have hYPowLe : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.depthBound2)
  have hBetaLe : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) hOneLeT).trans (le_self_pow₀ hOneLeBetaT (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.lo_le_Y.trans hYLeExp))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    hPowLeC.trans (hW.2.2.2.1.trans (sc.lo_le_Y.trans hYLeExp))
  have hInvExpLe : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) hBetaLe).trans hInvBetaLeTau
  have hFiveLeExp : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, hAux2⟩ := pow_four_dominates hFiveLeExp
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have hQ2Lower : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have hQ2Upper : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, hExpFour]; exact Nat.floor_le (by positivity)
  have hQ2Pos : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have hQTwoNeZero2 : NeZero Q₂ := ⟨hQ2Pos.ne'⟩
  have hTauQ2 : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right hInvExpLe (Nat.cast_nonneg _))
  have hQ2Bound : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul hYPowLe hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := sharpenScale sc hFourTLeG hELe hTauLeFour
  have hTLe19 : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have hValidScale4 : GridParameters cH sc g ((4 * sc.T) ^ 6) := wide_scale_parameters_of_pow_le hW (by linarith) hPowerBound15 hPowLeC
  have hData : GridParameters cH S g ((4 * sc.T) ^ 6) := hValidScale4
  have hstMono : IsDecreasingProfile sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have hNonempty : Nonempty (w.VanishingWeights S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) hTLe19 le_rfl hData (hPowLeC.trans hGAux) (hTauLe.trans (inv_anti₀ (by positivity) hPowerBound15)) hInvBetaLeTau
      a Q₂ hstMono hon hle hQ2Bound hQ2Upper
  obtain ⟨J', hJ'⟩ := Setup2.VanishingWeights.of_le_params w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    hELe le_rfl le_rfl J.hat
  obtain ⟨J₀', hWeights⟩ := Setup2.VanishingWeights.of_le_params w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) hInvPowLe hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, hQ2Upper, hNonempty, ⟨J', hJ'⟩, J₀', hWeights⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hTPos4.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact hTauLe.trans (inv_anti₀ (by positivity) (hTPowLeTC _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end ZetaTheory.ProductCompatibleRescaling.CommonSupportConstruction
