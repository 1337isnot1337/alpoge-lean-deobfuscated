/- Reading edition
Derives numeric consequences of regime parameters such as positivity of widths, lower
bounds on scales, exponential estimates for growth steps and polynomial comparisons used
for tiling constructions.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightRegimeAndThresholdSums
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates

theorem IsAdmissibleModulus.mono {κ κ' : ℕ} {ω : PrimeWeights2} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : IsAdmissibleModulus κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    IsAdmissibleModulus κ ω m ℓ S wd n q := by
  refine ⟨fun P hP => le_trans ?_ (hB.1 P hP), hB.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hκ) (by positivity)

namespace RegimeParams
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem m_ge_million (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem levelScale_pos (g : ExtendedGridPoint) (L : ℕ) : 0 < g.scaledLevel2 L :=
  mul_pos g.beta_pos (Real.exp_pos _)

theorem one_le_S2 (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  exact le_trans (one_le_pow₀ hm) hR.hMPowLe3

theorem one_le_k (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.one_le_S2) hR.hSkLe

theorem eight_levelScale_le_wd (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : 8 * g.scaledLevel2 L ≤ wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := levelScale_pos g L
  have hEightLeMPow : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) :=
    le_trans hm (le_self_pow₀ (by linarith) (by omega))
  nlinarith [hR.hLowerLe]

theorem wd_pos (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : 0 < wd := by
  have := hR.eight_levelScale_le_wd; have := levelScale_pos g L; linarith

theorem eight_levelScale_le_m_wd (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : 8 * g.scaledLevel2 L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.eight_levelScale_le_wd; have := hR.wd_pos
  nlinarith

theorem eight_m_wd_le_m_sq_wd (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.wd_pos
  have : (m : ℝ) ^ 2 * wd = m * (m * wd) := by ring
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) (by assumption)
  rw [this]; nlinarith

end RegimeParams

theorem exp_eta_le (g : ExtendedGridPoint) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.eta_pos (by linarith [g.etaLe2])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.etaLe2]) (by norm_num)]; linarith [g.etaLe2]
  linarith

theorem sum_finProd_eq {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace RegimeParams
variable {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem ratio_mem_Icc (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have ha : 0 < (m : ℝ) ^ 2 * wd := by
    have := hR.wd_pos
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
    positivity
  have he := exp_eta_le g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

theorem endpoints_data (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) {iA tA : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ tA α ∧ tA α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (tA α * g.η) ∧
      g.β * Real.exp (tA α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    TilingParams g L m (2 ^ h) k wd (fun α => g.β * Real.exp (tA α * g.η) / ((m : ℝ) ^ 2 * wd)) iA tA where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  hOneLeA4 := Nat.one_le_two_pow
  hMLeA := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have : (m : ℝ) ≤ 2 ^ h := le_trans (le_self_pow₀ hm (by norm_num)) hR.hAOne8
    exact_mod_cast this
  hLBound10 := hR.hLBound10
  hMEtaLeOne := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 40 := le_self_pow₀ hm (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
    calc (m : ℝ) * g.η ≤ (m : ℝ) * ((m : ℝ) ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left hR.etaLe2 (by linarith)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact hp
  k_pos := by have := hR.one_le_k; exact_mod_cast this
  hWdPos2 := hR.wd_pos
  hRadiusMem := fun α hα => hR.ratio_mem_Icc (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles := by
    intro α hα
    obtain ⟨h0, h1, h2, -, -, -⟩ := hE α hα
    refine ⟨?_, h0, h1⟩
    have hM := hR.eight_levelScale_le_m_wd
    have hj := levelScale_pos g L
    have hlt : g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η) := by
      have : g.scaledLevel2 L = g.β * Real.exp (L * g.η) := rfl
      linarith
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hlt g.beta_pos.le)
    have h4 := lt_of_mul_lt_mul_right h3 g.eta_pos.le
    exact_mod_cast h4.le
  hRatioLower := by
    intro α hα
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    obtain ⟨hr1, hRSecondBound⟩ := hR.ratio_mem_Icc h1 h2
    have hVarPos := hR.wd_pos
    have hk := hR.one_le_k
    have hj := levelScale_pos g L
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hkj := hR.hMWdLe
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  top_eq := by
    intro α hα
    have ha : (m : ℝ) ^ 2 * wd ≠ 0 := by
      have := hR.wd_pos
      have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
      positivity
    exact div_mul_cancel₀ _ ha
  low_le := by
    intro α hα
    obtain ⟨-, -, h2, -, -, -⟩ := hE α hα
    have hM := hR.eight_levelScale_le_m_wd
    have hj := levelScale_pos g L
    linarith


theorem beta_le_levelScale_third (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.scaledLevel2 L / 3 := by
  have hk := hR.one_le_k
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hkm2 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)
  have hThreeLeW : 3 ≤ g.levelScale2 L := by have := hR.hKMSqLe; nlinarith
  show g.β ≤ g.β * g.levelScale2 L / 3
  have := g.beta_pos
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem one_le_four_m_sq_wd_S (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
  have hS := hR.one_le_S2
  have hk := hR.one_le_k
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hOneLeMSq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have hkm2 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk hOneLeMSq
  have hThreeLeW : 1 ≤ g.levelScale2 L := by have := hR.hKMSqLe; nlinarith
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS hThreeLeW)) hR.hSPowLeBeta2
  have hj : 1 ≤ g.scaledLevel2 L := one_le_mul_of_one_le_of_one_le hβ hThreeLeW
  have hVarPos := hR.eight_levelScale_le_wd
  have h1 : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le hOneLeMSq (by linarith)
  nlinarith

theorem log_m_le_ell_pow (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hS : ((40 * κ : ℕ) : ℝ) * Real.log m ≤ ℓ := by
    have := Real.log_le_log (pow_pos (by linarith) _) hR.hMPowLe3
    rw [Real.log_pow] at this; linarith [hR.hLogBound32]
  have hκ : (400 : ℝ) ≤ ((40 * κ : ℕ) : ℝ) := by
    have := hR.hKappaBound10; exact_mod_cast (by omega : 400 ≤ 40 * κ)
  have hℓ := hR.hBaseBound9
  have h2 : ℓ ^ 2 ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) hc
  nlinarith [mul_le_mul_of_nonneg_right hκ hlm]

theorem card_sq_le_S_cube (hR : RegimeParams κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  have hm : (4 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hA := hR.hCastBound3
  have hS := hR.one_le_S2
  have hTwoPowNonneg : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h12 : (2 : ℝ) ^ h * 2 ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hA hA hTwoPowNonneg (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h13 : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ) := by
    calc 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) * (m : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ 13 := by ring
      _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ (by linarith) (by have := hR.hKappaBound10; omega)
  push_cast
  calc (2 : ℝ) ^ h * 2 ^ h ≤ S := h12.trans (h13.trans hR.hMPowLe3)
    _ ≤ S ^ 3 := le_self_pow₀ hS (by norm_num)

end RegimeParams

theorem pow_ell_bound {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (hPowerLowerBound : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have h2 : 200 * ℓ ≤ ℓ ^ 2 := by nlinarith
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _)
          (by linarith)
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ h1 (by omega)

end ZeroEstimates
