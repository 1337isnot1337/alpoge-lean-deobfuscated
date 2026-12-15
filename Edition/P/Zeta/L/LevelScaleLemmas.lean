/- Reading edition
Proves monotonicity of level data in the exponent, extracts scale bounds, and gives the
quadratic inequality 2a⟨f,C⟩ − a²‖C‖² ≤ ‖f‖² with a norm triangle bound.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.S.SignedExpansionNormAndReduction
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.LevelScaleLemmas

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem scale_hypotheses_antitone {c c' : ℕ} (hcc : c ≤ c') {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hT : (100 : ℝ) ≤ sc.T)
    (hOneLeBetaT6 : 1 ≤ g.β * sc.T) (hY : 0 ≤ sc.Y) {Pl Rest σ : Type} [Fintype σ] {e : PairDecomposition Pl Rest σ} {st : σ → ℕ → ℝ → ℝ≥0}
    {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (h : LevelInductionData c' sc g e st m l L q₀ N Q H) :
    LevelInductionData c sc g e st m l L q₀ N Q H := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hT
  have hTPowLe : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hOneLeT5 hcc
  have hBetaTPowLe : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaT6 hcc
  refine { h with alphaSizeBound := fun α => ?_, alphaProductBound := fun α => ?_, alphaBound2 := fun α => ?_, piBound := fun π => ?_ }
  · have h1 := h.alphaSizeBound α
    have h2 : (0 : ℝ) ≤ (q₀ : ℝ) ^ m := by positivity
    nlinarith
  · have h1 := h.alphaProductBound α
    have h2 : (0 : ℝ) ≤ (N α : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h1 := h.alphaBound2 α
    have h2 : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg hY _
    nlinarith
  · have h1 := h.piBound π
    have hH : 0 ≤ H := le_trans zero_le_one h.one_le_height_of_totalRadius_pos
    have h2 : (0 : ℝ) ≤ (Q (e.lo π) : ℝ) := Nat.cast_nonneg _
    have h3 : H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) ≤ H * (g.β * sc.T) ^ c' * 1 * Q (e.lo π) := by gcongr
    linarith

theorem scale_bounds_of_harmonic_balance2 {c : ℕ} (hc : 1 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hR : ScaleConditions2 c sc g) {σ' : ℝ≥0}
    (hσ1 : 1 ≤ σ') {Θ : ℝ} (hOneLeBetaT6 : Real.log (g.β * sc.T) ≤ Θ) (hNLogYLe : sc.n * Real.log sc.Y ≤ Θ)
    (hΛ : ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ) :
    (100 : ℝ) ≤ sc.T ∧ 1 ≤ g.β * sc.T ∧ 0 ≤ sc.Y ∧ 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ ∧
      ∀ c' : ℕ, c' ≤ c → ((σ' : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hHundredLeT
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT5 hc
    linarith
  have hTenThousandLeBetaT : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨hHundredLeT, by linarith, ?_, ?_, ?_, ?_⟩
  · have h1 : (g.β * sc.T) ^ c ≤ sc.lo := hR.2.2.2.2.1
    have h2 : sc.lo ≤ sc.Y := sc.lo_le_Y
    have h3 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
    linarith
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.one_le_log_Y
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith
  · intro c' hc'
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G * sc.T := by
      have ha : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
      have hOneLeG : (1 : ℝ) ≤ sc.G := le_trans hOneLeT5 sc.threshold_le_half
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hOneLeG) hOneLeT5
    exact le_trans (pow_le_pow_right₀ h1 hc') hΛ

theorem nat_cast_mul_pow_le_pow_of_add_le {K a c : ℕ} (hc : a + K ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) : (K : ℝ) * Θ ^ a ≤ Θ ^ c := by
  have hcs : c = a + (c - a) := by omega
  rw [hcs, pow_add, mul_comm (Θ ^ a)]
  have h1 : (K : ℝ) ≤ Θ ^ (c - a) := by
    have h2 : (K : ℝ) ≤ 2 ^ (c - a) := by
      have h3 : K < 2 ^ K := Nat.lt_two_pow_self
      have h4 : 2 ^ K ≤ 2 ^ (c - a) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast (le_of_lt (lt_of_lt_of_le h3 h4))
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) hΘ _)
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (by linarith) _)

theorem gram_quadratic_le_norm_sq (w : ZeroEstimates.Setup2) (f C : w.A.M.F) {a : ℝ} (ha : 0 ≤ a) :
    2 * a * pairing2 f C - a ^ 2 * norm2 C ^ 2 ≤ norm2 f ^ 2 := by
  have h1 : pairing2 f C ≤ norm2 f * norm2 C := le_trans (le_abs_self _) (abs_inner_le_norm_mul_norm f C)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * a)
  nlinarith [sq_nonneg (norm2 f - a * norm2 C)]

theorem norm_le_norm_add_dist2 (w : ZeroEstimates.Setup2) (x y : w.A.M.F) : norm2 x ≤ norm2 y + dist x y := by
  have h1 := dist_sq_eq_norm_sq_sub_inner x y
  have h2 := (abs_le.1 (abs_inner_le_norm_mul_norm x y)).2
  have h3 := dist_nonneg (x := x) (y := y)
  have h4 := normOf_nonneg x
  have h5 := normOf_nonneg y
  nlinarith [sq_nonneg (norm2 x - norm2 y - dist x y), sq_nonneg (norm2 x - norm2 y + dist x y)]

theorem log_card_box_le {σ : Type} [Fintype σ] [DecidableEq σ] (N : σ → ℕ) [∀ α, NeZero (N α)] {Θ : ℝ}
    (hN : ∀ α, Real.log (N α) ≤ Θ) : Real.log (Fintype.card (WeightedStepFiberCompatibility.Box N)) ≤ Fintype.card σ * Θ := by
  have hc : (Fintype.card (WeightedStepFiberCompatibility.Box N) : ℝ) = ∏ α, (N α : ℝ) := by
    simp [WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card]
  rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
  calc ∑ α, Real.log (N α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => hN α
    _ = Fintype.card σ * Θ := by simp

end ZetaTheory.IsAdmissibleZeta.LevelScaleLemmas
