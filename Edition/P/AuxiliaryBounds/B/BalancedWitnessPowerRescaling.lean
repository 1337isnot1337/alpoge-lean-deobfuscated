/- Reading edition
Rescales a balanced witness by replacing T with Tᵏ while preserving the prime weighting
and depth and controlling the new error and growth parameters.
-/

module
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.H.HarmonicBalanceRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates

theorem exists_balanced_witness_pow_rescale (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ k : ℕ) (hc₁ : 1 ≤ c₁)
    (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → ∃ sc' : InfiniteDepthScaling,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.HasBalancedWitness c₁ sc' g := by
  refine ⟨45 * k * c₁ + 5 * k, fun w sc g hSizeAux => ?_⟩
  obtain ⟨hR, -, hSizeCondition, hcLarge⟩ := hSizeAux
  obtain ⟨⟨he, hτ⟩, hK, hExp, hTPowLeBeta, hBetaLeLo, hLoBound, hlo, hThin, hY⟩ := hR
  have hKNeZero : k ≠ 0 := by omega
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ hOneLeT h
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hBetaPos : (0 : ℝ) < g.β := g.beta_pos
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaMulTPowMono : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ hOneLeBetaMulT h
  have hExponentLe : k * c₁ ≤ 45 * k * c₁ + 5 * k := by nlinarith
  have hTPowPowLe : (sc.T ^ k) ^ c₁ ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul]; exact hmono hExponentLe
  have h1 : (sc.T ^ k) ^ c₁ ≤ g.β := hTPowPowLe.trans hTPowLeBeta
  have h2 : (sc.T ^ k) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by nlinarith)) hTPowLeBeta
  have h4 : (g.β * sc.T ^ k) ^ c₁ ≤ (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc (g.β * sc.T ^ k) ^ c₁ ≤ ((g.β * sc.T) ^ k) ^ c₁ := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ hOneLeBeta hKNeZero
      _ = (g.β * sc.T) ^ (k * c₁) := by rw [← pow_mul]
      _ ≤ _ := hBetaMulTPowMono hExponentLe
  have h5 : ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 ≤
      (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 = (g.β * sc.T ^ (2 * k)) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ (2 * k)) ^ (20 * c₁) := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ hOneLeBeta (by omega)
      _ = (g.β * sc.T) ^ (2 * k * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := hBetaMulTPowMono (by nlinarith)
  have hTLeTPowK : sc.T ≤ sc.T ^ k := le_self_pow₀ hOneLeT hKNeZero
  have hX1 : (1 : ℝ) ≤ (sc.T ^ k) ^ c₁ := one_le_pow₀ (one_le_pow₀ hOneLeT)
  have hTPowPowPos : (0 : ℝ) < (sc.T ^ k) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have hTPowKLePow : sc.T ^ k ≤ (sc.T ^ k) ^ c₁ := le_self_pow₀ (one_le_pow₀ hOneLeT) (by omega)
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hGNonneg : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_T]) sc.threshold_le_half
  have hLargeTPowPos : (0 : ℝ) < sc.T ^ (45 * k * c₁ + 5 * k) := pow_pos hTPos _
  have hinv : sc.T ^ (45 * k * c₁ + 5 * k) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ hLargeTPowPos he0]; exact he
  have h3 : ((sc.T ^ k) ^ c₁) ^ 2 ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hYX : ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (45 * k * c₁ + 5 * k) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have hTPowKLeMax : sc.T ^ k ≤ max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ k ≤ g.β * sc.T ^ k := le_mul_of_one_le_left (by positivity) hOneLeBeta
      _ ≤ (g.β * sc.T ^ k) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := k) hOneLeT]) (by omega)
  have hInvBetaLeFourth : g.β⁻¹ ≤ (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 := by
    have : (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 = ((sc.T ^ k) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) / ((sc.T ^ k) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans hLoBound
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.card_le2
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ k) ^ c₁ * sc.G * (sc.T ^ k) ^ c₁ * sc.e = sc.G * (((sc.T ^ k) ^ c₁) ^ 2 * sc.e) := by
            ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ k, e := ((sc.T ^ k) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁), lo := sc.lo, Y := sc.Y,
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hTLeTPowK,
      hundred_le_T := sc.hundred_le_T.trans hTLeTPowK, threshold_le_half := hTPowKLeMax, tPowInvPos := inv_pos.mpr hTPowPowPos,
      power_bound := by rw [one_div]; exact inv_anti₀ (by positivity) hTPowKLePow, eps_pos := inv_pos.mpr hBetaPos,
      tLe := hInvBetaLeFourth, card_le2 := hΛ }
  have hζ : (sc.T ^ (45 * k * c₁ + 5 * k))⁻¹ ≤ ((sc.T ^ k) ^ c₁)⁻¹ := inv_anti₀ hTPowPowPos hTPowPowLe
  have hW : GridSizeBounds c₁ sc' g sc'.T :=
    ⟨hK.trans hTLeTPowK, hExp.trans hTLeTPowK, h1, h4.trans hBetaLeLo, h4.trans hLoBound, hlo, fun P hP => by
      obtain ⟨ha, hb⟩ := hThin P hP
      refine ⟨ha, hb.trans ?_⟩
      gcongr, hY⟩
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, hW⟩, hW, Setup2.HasVanishingLift.mono w hζ hSizeCondition, hcLarge.trans hTLeTPowK⟩
  show (sc.T ^ k) ^ c₁ * sc.e ≤ ((sc.T ^ k) ^ c₁)⁻¹
  have hTPowPowNeZero : (sc.T ^ k) ^ c₁ ≠ 0 := hTPowPowPos.ne'
  calc (sc.T ^ k) ^ c₁ * sc.e = ((sc.T ^ k) ^ c₁) ^ 2 * sc.e * ((sc.T ^ k) ^ c₁)⁻¹ := by
        first | (field_simp; ring) | field_simp
    _ ≤ 1 * ((sc.T ^ k) ^ c₁)⁻¹ := by gcongr
    _ = ((sc.T ^ k) ^ c₁)⁻¹ := one_mul _

end ZeroEstimates.Field.Quantitative2
