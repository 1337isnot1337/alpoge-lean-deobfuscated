/- Reading edition
Given band approximants, produces a refined scale and new moduli satisfying the regularity
conditions at a new exponent, with logarithmic bounds and preserved scale gaps.
-/

module
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.H.HarmonicScalingForVanishingWeights
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility

namespace BoundedStep2

theorem is_decreasing_profile_mono2 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (h : IsDecreasingProfile m a) (hmn : m ≤ n) : IsDecreasingProfile n a :=
  ⟨h.1, h.2.1, h.2.2.1, fun j hj => h.2.2.2 j (hmn.trans hj)⟩

end BoundedStep2

theorem exists_refined_scale (hS : BandApproximantExists) (c' : ℕ) (hc' : 1 ≤ c') :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∃ (sc₂ : InfiniteDepthScaling) (Q₂ : σ → ℕ) (_ : ∀ α, NeZero (Q₂ α)) (_ : ∀ α, w.VanishingWeights sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω ∧ sc₂.n = sc.n ∧ sc₂.lo = sc.lo ∧ sc₂.Y = sc.Y ∧ sc.T ≤ sc₂.T ∧ sc.e ≤ sc₂.e ∧
      sc₂.G = sc.G ∧ sc₂.τ = sc.τ ∧ ScaleConditions2 c' sc₂ g ∧
      (∀ α, Real.exp (sc.T / 100) * sc.T ^ c ≤ Q₂ α) ∧ (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) ∧
      scaleGap e Q₂ (H * (g.β * sc.T) ^ c) 1 := by

  obtain ⟨ci, hci⟩ := ZetaTheory.SelectedCoordinatePairs.HarmonicRescaling.exists_rescaling_vanishing_weights hS c' 2 hc' le_rfl
  refine ⟨ci, ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hHSpec
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hR.2.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hG' : (g.β * sc.T) ^ ci ≤ sc.G := (pow_le_pow_right₀ hOneLeBetaT hc).trans hG
  obtain ⟨sc', hω, hn, hlo, hY, hTLeSq, -, hee, hGLePow, hτ, hBalance, -, -, hAgreeUpper⟩ := hci w sc g (ScaleConditions2.mono hc hR) hG'
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = ⌈Real.exp (3 * sc.T / 2)⌉₊ := ⟨_, rfl⟩
  have hK1 : Real.exp (3 * sc.T / 2) ≤ K := hK ▸ Nat.le_ceil _
  have hK2 : (K : ℝ) < Real.exp (3 * sc.T / 2) + 1 := hK ▸ Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hKPos : 0 < K := by exact_mod_cast (Real.exp_pos _).trans_le hK1
  have hQPos2 : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have hQPosReal : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast hQPos2 α
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ Q α := fun α => by exact_mod_cast hQPos2 α
  have hQLeExp : ∀ α, (Q α : ℝ) ≤ Real.exp (sc.T / 100) := fun α => by
    rw [← Real.exp_log (hQPosReal α)]
    exact Real.exp_le_exp.mpr (hHSpec.hLogQLe6 α)
  have hTPowLeQ : ∀ α, sc.T ^ c ≤ (Q α : ℝ) := fun α => by
    have h1 := hHSpec.alphaProductBound α
    have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    have h3 : 0 ≤ sc.T ^ c := pow_nonneg (by linarith) _
    nlinarith
  have hExpLeKQ : ∀ α, Real.exp (3 * sc.T / 2) ≤ ((K * Q α : ℕ) : ℝ) := fun α => by
    push_cast
    calc Real.exp (3 * sc.T / 2) ≤ K := hK1
      _ = K * 1 := (mul_one _).symm
      _ ≤ K * Q α := mul_le_mul_of_nonneg_left (hOneLeQ α) (Nat.cast_nonneg _)
  have hKQLeExp : ∀ α, ((K * Q α : ℕ) : ℝ) ≤ Real.exp (2 * sc.T) := fun α => by
    push_cast
    have he1 : 1 ≤ Real.exp (3 * sc.T / 2) := Real.one_le_exp (by linarith)
    have hTwoLeExp : 2 ≤ Real.exp (49 * sc.T / 100) := by
      have := Real.add_one_le_exp (49 * sc.T / 100)
      have := sc.hundred_le_T
      linarith
    calc (K : ℝ) * Q α ≤ (Real.exp (3 * sc.T / 2) + 1) * Real.exp (sc.T / 100) :=
          mul_le_mul hK2.le (hQLeExp α) (hQPosReal α).le (by positivity)
      _ ≤ (2 * Real.exp (3 * sc.T / 2)) * Real.exp (sc.T / 100) := by gcongr; linarith
      _ = 2 * Real.exp (3 * sc.T / 2 + sc.T / 100) := by rw [Real.exp_add]; ring
      _ ≤ Real.exp (49 * sc.T / 100) * Real.exp (3 * sc.T / 2 + sc.T / 100) := by gcongr
      _ = Real.exp (2 * sc.T) := by rw [← Real.exp_add]; congr 1; ring
  have hKQNeZero : ∀ α, NeZero (K * Q α) := fun α => ⟨(Nat.mul_pos hKPos (hQPos2 α)).ne'⟩
  have hF : ∀ α, Nonempty (w.VanishingWeights sc' (K * Q α) (st α)) := fun α =>
    hAgreeUpper (st α) (K * Q α) (BoundedStep2.is_decreasing_profile_mono2 (hHSpec.toBoundedStep α) hHSpec.depth) (hHSpec.tiles α) (hHSpec.le_one α)
      (hExpLeKQ α) (hKQLeExp α)
  refine ⟨sc', fun α => K * Q α, hKQNeZero, fun α => (hF α).some, hω, hn, hlo, hY, ?_, hee, hGLePow, hτ, hBalance,
    ?_, ?_, ?_⟩
  · rw [hTLeSq]
    nlinarith
  · intro α
    show Real.exp (sc.T / 100) * sc.T ^ c ≤ ((K * Q α : ℕ) : ℝ)
    push_cast
    calc Real.exp (sc.T / 100) * sc.T ^ c ≤ Real.exp (3 * sc.T / 2) * Q α :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith)) (hTPowLeQ α) (pow_nonneg (by linarith) _)
            (Real.exp_pos _).le
      _ ≤ K * Q α := mul_le_mul_of_nonneg_right hK1 (hQPosReal α).le
  · intro α
    show Real.log ((K * Q α : ℕ) : ℝ) ≤ 2 * sc.T
    have hp : (0 : ℝ) < ((K * Q α : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hKPos (hQPos2 α)
    calc Real.log ((K * Q α : ℕ) : ℝ) ≤ Real.log (Real.exp (2 * sc.T)) := Real.log_le_log hp (hKQLeExp α)
      _ = 2 * sc.T := Real.log_exp _
  · intro π
    have hg := hHSpec.piBound π
    show H * (g.β * sc.T) ^ c * 1 * ((K * Q (e.lo π) : ℕ) : ℝ) ≤ ((K * Q (e.up π) : ℕ) : ℝ)
    push_cast
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc H * (g.β * sc.T) ^ c * 1 * (K * Q (e.lo π)) = K * (H * (g.β * sc.T) ^ c * 1 * Q (e.lo π)) := by ring
      _ ≤ K * Q (e.up π) := mul_le_mul_of_nonneg_left hg hK0

end ZetaTheory.IsAdmissibleZeta
