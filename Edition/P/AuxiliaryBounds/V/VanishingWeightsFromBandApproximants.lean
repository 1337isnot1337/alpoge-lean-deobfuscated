/- Reading edition
Shows that the existence of band approximants yields a constant c such that every bounded
decreasing band-constant profile has a vanishing-weights family once q and the scale
parameters satisfy polynomial size conditions.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

theorem vanishing_weights_of_band_approximant (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : BandApproximantExists L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.HasWitnessAtScale c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.VanishingWeights sc β q a) := by
  obtain ⟨cH, hH⟩ := h 1
  refine ⟨cH + 40, ?_⟩
  intro w β sc g T' hT hEOverT hW hG hτ hInvBetaLeTau a q _ ha hOn hle hHeightBound hq
  have hHundredLeT : 100 ≤ T' := sc.hundred_le_T.trans hT
  have hOneLeT : 1 ≤ T' := by linarith
  have hTPrimePos : 0 < T' := by linarith
  obtain ⟨⟨hK, hKEta, hBetaLe3, hlo, hΛ, -, -, -⟩, hScaleCond, hCLarge⟩ := id hW
  have hOneLtBeta : 1 < g.β := (one_lt_pow₀ (by linarith : (1 : ℝ) < T') (by omega)).trans_le hBetaLe3
  have hOneLtBetaTPrime : 1 < g.β * T' := by nlinarith
  have hBetaTPos : 0 < g.β * T' := by linarith
  have hPowMono : (g.β * T') ^ cH ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ hOneLtBetaTPrime.le (by omega)
  have hTPowMono : T' ^ cH ≤ T' ^ (cH + 40) := pow_le_pow_right₀ hOneLeT (by omega)
  have hTPowLeBetaT : T' ^ (cH + 40) ≤ (g.β * T') ^ (cH + 40) :=
    pow_le_pow_left₀ hTPrimePos.le (le_mul_of_one_le_left hTPrimePos.le hOneLtBeta.le) _
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hCardDLeTPrime : (Fintype.card w.D : ℝ) ≤ T' := hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans hCLarge)
  have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogQNonneg : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hLogQLeT : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left hLogQNonneg hOneLeCardD) hq
  obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.weightSum3]; norm_num)
  have hY : 0 ≤ sc.Y := le_trans (by positivity) (sc.bounded2 P hP).2
  have hRatioPowLe : (T' / T'⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul, ← pow_two, ← pow_mul]
    calc T' ^ (2 * 20) ≤ (g.β * T') ^ (2 * 20) :=
          pow_le_pow_left₀ hTPrimePos.le (le_mul_of_one_le_left hTPrimePos.le hOneLtBeta.le) _
      _ ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ hOneLtBetaTPrime.le (by omega)
      _ ≤ sc.ω.Λ := hΛ
  let sc' : InfiniteDepthScaling :=
    { ω := sc.ω, n := sc.n, T := T', e := T'⁻¹, τ := (T'⁻¹ / T') ^ 4, G := T', lo := sc.lo, Y := sc.Y,
      bounded2 := sc.bounded2, one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hT, hundred_le_T := hHundredLeT,
      threshold_le_half := le_rfl, tPowInvPos := inv_pos.2 hTPrimePos, power_bound := (one_div T').ge, eps_pos := by positivity,
      tLe := le_rfl, card_le2 := hRatioPowLe }
  have hW' : w.HasWitnessAtScale cH sc' g sc'.T := (Setup2.HasWitnessAtScale.mono_exponent w hW hOneLeT (by omega) : w.HasWitnessAtScale cH sc g T')
  have hYPowLeQ : sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cH ≤ q :=
    (mul_le_mul_of_nonneg_left hPowMono (pow_nonneg hY _)).trans hHeightBound
  have hq' : (q : ℝ) ≤ Real.exp sc'.T := (Real.log_le_iff_le_exp hQPos).1 (hLogQLeT.trans hT)
  obtain ⟨J⟩ := hH w β sc' g hW' a q ha hOn hle hYPowLeQ hq'
  have hR : T' ^ cH ≤ sc.G := hTPowMono.trans (hTPowLeBetaT.trans hG)
  have hB : g.β * T' ^ cH ≤ sc.G := by
    refine le_trans ?_ hG
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ hOneLtBeta.le (by omega)) (hTPowMono) (by positivity) (by positivity)
  have he : (T' ^ 1)⁻¹ ≤ sc.e := by rwa [pow_one]
  have hτ' : sc.τ ≤ (T' ^ (4 * 1 + 4))⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  obtain ⟨J', -⟩ := Setup2.RationalApproximantFamily.mono w J hR hB he hτ' he
  have hSupportedOn : w.Support2 sc.ω := Setup2.HasVanishingLift.supported4 w hScaleCond
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    intro m μ hμ
    obtain ⟨i, hi, hMuMem⟩ : ∃ i < g.K, μ ∈ g.windowBand i := by
      by_contra hNonzero
      push Not at hNonzero
      exact hμ (hOn.2 m μ hNonzero)
    obtain ⟨hMuLeft, hMuRight⟩ := hMuMem
    have hη := g.eta_pos
    have e1 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity)
    have e2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) := by
      gcongr
      exact_mod_cast hi
    refine ⟨by nlinarith, ?_⟩
    calc μ ≤ g.β * Real.exp ((i + 1) * g.η) := hMuRight
      _ ≤ g.β * T' := by gcongr; exact e2.trans hKEta
      _ < (g.β * T') ^ (cH + 40) := lt_self_pow₀ hOneLtBetaTPrime (by omega)
      _ ≤ sc.lo := hlo
  have hTenCardYPowLeTauQ : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc.τ * q := by
    have h2 : (g.β * T') ^ 2 ≤ (g.β * T') ^ (cH + 40) := pow_le_pow_right₀ hOneLtBetaTPrime.le (by omega)
    have hBetaPos : 0 < g.β := by linarith
    have hTenLeBetaTPrime : 10 ≤ g.β * T' := by nlinarith
    have hTenCardBetaLePow : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * T') ^ (cH + 40) := by
      refine le_trans ?_ h2
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * T' * g.β :=
            mul_le_mul_of_nonneg_right (by linarith) hBetaPos.le
        _ = 10 * (g.β * T') := by ring
        _ ≤ (g.β * T') * (g.β * T') := mul_le_mul_of_nonneg_right hTenLeBetaTPrime hBetaTPos.le
        _ = (g.β * T') ^ 2 := by ring
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * T') ^ (cH + 40) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * T') ^ (cH + 40)) := by ring
      _ ≤ sc.τ * q := mul_le_mul hInvBetaLeTau hHeightBound (by positivity) sc.eps_pos.le
  exact ⟨{ toRationalApproximantFamily := J', supported4 := hSupportedOn, toBoundedStep := ha, le_one := hle, supp := hsupp, «hat» := hTenCardYPowLeTauQ,
            q_le := hq }⟩

end ZeroEstimates.Field.Quantitative2
