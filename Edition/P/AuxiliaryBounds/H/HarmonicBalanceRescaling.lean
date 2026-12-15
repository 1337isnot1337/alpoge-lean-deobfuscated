/- Reading edition
Given a balance condition at a large enough exponent, produces new scale data with the
threshold raised to the twentieth power and error, gap and growth parameters adjusted so
balance holds at the smaller exponent.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates
open AuxiliaryTheory

theorem exists_balanced_rescaling (c₁ : ℕ) (hc₁ : 1 ≤ c₁) :
    ∃ c : ℕ, ∀ (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g → ∃ sc' : InfiniteDepthScaling,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 20 ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ ScalingGridBounds c₁ sc' g := by
  refine ⟨900 * c₁ + 100, fun sc g hR => ?_⟩
  obtain ⟨⟨he, hτ⟩, hK, hExp, hTPowLeBeta, hBetaLeLo, hLoBound, hlo, hThin, hY⟩ := hR
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ hOneLeT h
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
  have hBetaPos : (0 : ℝ) < g.β := g.beta_pos
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBetaMulTPowMono : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ hOneLeBetaMulT h
  have h1 : (sc.T ^ 20) ^ c₁ ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) hTPowLeBeta
  have h2 : (sc.T ^ 20) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by omega)) hTPowLeBeta
  have h3 : ((sc.T ^ 20) ^ c₁) ^ 2 ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hTPowIterLe : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ (900 * c₁ + 100) := by
    rw [← pow_mul]; exact hmono (by omega)
  have hBetaMulTPowFortyLe : g.β * sc.T ^ 40 ≤ (g.β * sc.T) ^ 40 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ hOneLeBeta (by norm_num)
  have hBetaMulTPowTwentyLe : g.β * sc.T ^ 20 ≤ (g.β * sc.T) ^ 20 := by
    rw [mul_pow]; gcongr; exact le_self_pow₀ hOneLeBeta (by norm_num)
  have h4 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by gcongr
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ _ := hBetaMulTPowMono (by omega)
  have h5 : ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 ≤ (g.β * sc.T) ^ (900 * c₁ + 100) := by
    calc ((g.β * sc.T ^ 20) ^ c₁ * (sc.T ^ 20) ^ c₁) ^ 20 = (g.β * sc.T ^ 40) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul, ← pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ 40) ^ (20 * c₁) := by gcongr
      _ = (g.β * sc.T) ^ (40 * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := hBetaMulTPowMono (by omega)
  have hTLePowTwenty : sc.T ≤ sc.T ^ 20 := le_self_pow₀ hOneLeT (by norm_num)
  have hX1 : (1 : ℝ) ≤ (sc.T ^ 20) ^ c₁ := one_le_pow₀ (one_le_pow₀ hOneLeT)
  have hTPowIterPos : (0 : ℝ) < (sc.T ^ 20) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have hTPowLeIter : sc.T ^ 20 ≤ (sc.T ^ 20) ^ c₁ := le_self_pow₀ (one_le_pow₀ hOneLeT) (by omega)
  have hGNonneg : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_T]) sc.threshold_le_half
  have he0 : 0 < sc.e := sc.tPowInvPos
  have hTPowLargePos : (0 : ℝ) < sc.T ^ (900 * c₁ + 100) := pow_pos hTPos _
  have hinv : sc.T ^ (900 * c₁ + 100) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ hTPowLargePos he0]; exact he
  have hYX : ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (900 * c₁ + 100) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have hTPowLeMax : sc.T ^ 20 ≤ max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ 20 ≤ g.β * sc.T ^ 20 := le_mul_of_one_le_left (by positivity) hOneLeBeta
      _ ≤ (g.β * sc.T ^ 20) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := 20) hOneLeT]) (by omega)
  have hBetaInvLe : g.β⁻¹ ≤ (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 := by
    have : (((sc.T ^ 20) ^ c₁)⁻¹ / sc.T ^ 20) ^ 4 = ((sc.T ^ 20) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) / ((sc.T ^ 20) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans hLoBound
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.card_le2
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ 20) ^ c₁ * sc.G * (sc.T ^ 20) ^ c₁ * sc.e = sc.G * (((sc.T ^ 20) ^ c₁) ^ 2 * sc.e) := by ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ 20, e := ((sc.T ^ 20) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ 20) ^ c₁ * sc.G) ((g.β * sc.T ^ 20) ^ c₁), lo := sc.lo, Y := sc.Y,
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hTLePowTwenty,
      hundred_le_T := sc.hundred_le_T.trans hTLePowTwenty, threshold_le_half := hTPowLeMax, tPowInvPos := inv_pos.mpr hTPowIterPos,
      power_bound := by rw [one_div]; exact inv_anti₀ (by positivity) hTPowLeIter, eps_pos := inv_pos.mpr hBetaPos,
      tLe := hBetaInvLe, card_le2 := hΛ }
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, ?_, ?_, h1, h4.trans hBetaLeLo, h4.trans hLoBound, hlo, ?_, hY⟩⟩
  · show (sc.T ^ 20) ^ c₁ * sc.e ≤ ((sc.T ^ 20) ^ c₁)⁻¹
    have hTPowIterNeZero : (sc.T ^ 20) ^ c₁ ≠ 0 := hTPowIterPos.ne'
    calc (sc.T ^ 20) ^ c₁ * sc.e = ((sc.T ^ 20) ^ c₁) ^ 2 * sc.e * ((sc.T ^ 20) ^ c₁)⁻¹ := by
          first | (field_simp; ring) | field_simp
      _ ≤ 1 * ((sc.T ^ 20) ^ c₁)⁻¹ := by gcongr
      _ = ((sc.T ^ 20) ^ c₁)⁻¹ := one_mul _
  · exact hK.trans hTLePowTwenty
  · exact hExp.trans hTLePowTwenty
  · intro P hP
    obtain ⟨ha, hb⟩ := hThin P hP
    refine ⟨ha, hb.trans ?_⟩
    gcongr

end ZeroEstimates
