/- Reading edition
Shows that grid extension preserves band constancy and constructs an intermediate scaling
supporting quantitative approximants for sufficiently large moduli.
-/

module
public import P.AuxiliaryBounds.S.SphereCapTranslatedCopyData
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem band_constant_extended_grid2 {g : ExtendedGridPoint} {T : ℝ} {a : ℕ → ℝ → ℝ≥0} (h : g.IsBandConstant a) : (extendedGrid g T).IsBandConstant a := by
  obtain ⟨h1, h2⟩ := h
  have hTensorNotMemEarlier : ∀ {i j : ℕ} {μ : ℝ}, j < i → μ ∈ g.windowBand i → μ ∉ g.windowBand j := by
    intro i j μ hji hi hj
    obtain ⟨hi1, -⟩ := hi
    obtain ⟨-, hj2⟩ := hj
    have hle : g.β * Real.exp (((j : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((i : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.succ_le_of_lt hji) g.eta_pos.le)) g.beta_pos.le
    linarith
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => h2 m μ fun i hi => hμ i (lt_of_lt_of_le hi (Nat.le_add_right _ _))⟩
  by_cases hILtK3 : i < g.K
  · exact h1 m i hILtK3 μ hμ μ' hμ'
  · have z : ∀ ν ∈ g.windowBand i, a m ν = 0 := fun ν hν => h2 m ν fun j hj => hTensorNotMemEarlier (by omega) hν
    rw [z μ hμ, z μ' hμ']

set_option maxHeartbeats 800000 in
theorem exists_intermediate_band_approximants (hH : BandApproximantExists L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) :
    ∃ cH : ℕ, c₂ ≤ cH ∧ ∀ cF : ℕ, cH + 10 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
      ∀ (w : Setup2 L) (sc sc₂ : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → sc.T⁻¹ ≤ g.η →
        IsCompatibleRescaling w sc sc₂ g c₂ cF →
        ∃ sc₁ : InfiniteDepthScaling, (sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧ sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y) ∧ sc₁.T = sc₂.T ∧
          sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧ sc.e ≤ sc₁.e ∧ sc.G ≤ sc₁.G ∧
          sc₂.T ^ 3 * sc₁.G ≤ sc₂.G ∧ Real.log (sc₁.G / sc₁.e) ≤ sc₂.T ∧
          ∀ (component2 : L ≃ₐ[ℚ] L) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a →
            (extendedGrid g sc.T).IsBandConstant a → (∀ m μ, a m μ ≤ 1) → sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ q →
            (Fintype.card w.D : ℝ) * Real.log q ≤ sc₂.T →
            ∃ J : w.VanishingWeights sc₁ component2 q a, ∀ X, Uniform2 X → w.PathApproximation (J.Y X) (sc₂.T ^ cH) (g.β * sc₂.T ^ cH) sc₁.e := by
  obtain ⟨c, hc⟩ := hH (c₂ + 10)
  refine ⟨c + c₂, by omega, fun cF hcF => ⟨600 * (c + 2 * c₂ + 10) + 700, fun c' hc' w sc sc₂ g hR hη hI => ?_⟩⟩
  obtain ⟨⟨hω, hn, hlo, hY, hUpperBound⟩, -, ⟨-, hInnerLeft, hInnerRight⟩, hInputAux, hTransformBound, hSqBound⟩ := hI
  obtain ⟨⟨⟨heR, -⟩, -, -, hTPowLeBeta, hBetaLeLo, hLatticeMul, hLoBound, hThin, hYBound⟩, -, hSizeCond, hcLarge⟩ := hR
  obtain ⟨⟨-, hK2, hSqAux, -, hLoSqBound, -⟩, -⟩ := hSqBound
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLe : sc.T ≤ sc₂.T := by rw [hUpperBound]; exact le_self_pow₀ hOneLeT (by norm_num)
  have hHundredLeTTwo : (100 : ℝ) ≤ sc₂.T := sc₂.hundred_le_T
  have hOneLeTTwo : (1 : ℝ) ≤ sc₂.T := by linarith
  have hTTwoPos : (0 : ℝ) < sc₂.T := by linarith
  have hTTwoPow : ∀ k : ℕ, sc₂.T ^ k = sc.T ^ (30 * k) := fun k => by rw [hUpperBound, ← pow_mul]
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hTPowLeBeta
  have hOneLtBeta : (1 : ℝ) < g.β := (one_lt_pow₀ (by linarith) (by omega)).trans_le hTPowLeBeta
  have hBetaPos : (0 : ℝ) < g.β := g.beta_pos
  have hOneLeBetaMulT : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hOneLeBetaTTwo : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeTTwo
  have hOneLtBetaTTwo : (1 : ℝ) < g.β * sc₂.T := hOneLtBeta.trans_le (le_mul_of_one_le_right hBetaPos.le hOneLeTTwo)
  have hBetaTTwoPowLe : ∀ k : ℕ, (g.β * sc₂.T) ^ k ≤ (g.β * sc.T) ^ (30 * k) := fun k => by
    rw [pow_mul, hUpperBound]
    refine pow_le_pow_left₀ (by positivity) ?_ k
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by norm_num)) (by positivity)
  have hGNonneg : 0 ≤ sc.G := by linarith [sc.threshold_le_half]
  have he1 : sc.e ≤ (sc₂.T ^ (c₂ + 10))⁻¹ :=
    heR.trans (inv_anti₀ (by positivity) (by rw [hTTwoPow]; exact pow_le_pow_right₀ hOneLeT (by omega)))
  have hTTwoLeMax : sc₂.T ≤ max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    le_max_of_le_right ((le_self_pow₀ hOneLeTTwo (by omega)).trans (le_mul_of_one_le_left (by positivity) hOneLeBeta))
  have hInvPowLeInvTTwo : (sc₂.T ^ (c₂ + 10))⁻¹ ≤ 1 / sc₂.T := by
    rw [one_div]; exact inv_anti₀ hTTwoPos (le_self_pow₀ hOneLeTTwo (by omega))
  have hτ_le : sc₂.τ ≤ ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 := by
    have h4 : ((sc₂.T ^ (c₂ + 10))⁻¹ / sc₂.T) ^ 4 = (sc₂.T ^ (4 * c₂ + 44))⁻¹ := by
      field_simp; ring
    rw [h4]; exact hInnerRight
  have hRatioPowLeLambda : (max sc.G (g.β * sc₂.T ^ (c + c₂)) / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G (g.β * sc₂.T ^ (c + c₂)) with h | h
    · rw [max_eq_right h, div_inv_eq_mul]
      have hb : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) ≤ (g.β * sc₂.T) ^ (c + 2 * c₂ + 10) := by
        have : g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10) = g.β * sc₂.T ^ (c + 2 * c₂ + 10) := by ring
        rw [this, mul_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeBeta (by omega)) (by positivity)
      calc (g.β * sc₂.T ^ (c + c₂) * sc₂.T ^ (c₂ + 10)) ^ 20 ≤ ((g.β * sc₂.T) ^ (c + 2 * c₂ + 10)) ^ 20 :=
            pow_le_pow_left₀ (by positivity) hb 20
        _ ≤ ((g.β * sc.T) ^ (30 * (c + 2 * c₂ + 10))) ^ 20 := pow_le_pow_left₀ (by positivity) (hBetaTTwoPowLe _) 20
        _ = (g.β * sc.T) ^ (600 * (c + 2 * c₂ + 10)) := by rw [← pow_mul]; ring_nf
        _ ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hOneLeBetaMulT (by omega)
        _ ≤ sc.ω.Λ := hLatticeMul
    · rw [max_eq_left h]
      calc (sc.G / (sc₂.T ^ (c₂ + 10))⁻¹) ^ 20 ≤ (sc.G / sc.e) ^ 20 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hGNonneg sc.tPowInvPos he1) 20
        _ ≤ sc.ω.Λ := sc.card_le2
  obtain ⟨sc₁, hScaleOneOmegaEq, hScaleOneNEq, hScaleOneLo, hInvNLeScale, hOneLeTPow, hScaleOneTau, hScaleOneAux, hScaleOneFinal⟩ : ∃ sc₁ : InfiniteDepthScaling, sc₁.ω = sc.ω ∧ sc₁.n = sc.n ∧
      sc₁.lo = sc.lo ∧ sc₁.Y = sc.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ ∧ sc₁.e = (sc₂.T ^ (c₂ + 10))⁻¹ ∧
      sc₁.G = max sc.G (g.β * sc₂.T ^ (c + c₂)) :=
    ⟨{ ω := sc.ω, n := sc.n, T := sc₂.T, e := (sc₂.T ^ (c₂ + 10))⁻¹, τ := sc₂.τ,
       G := max sc.G (g.β * sc₂.T ^ (c + c₂)), lo := sc.lo, Y := sc.Y, bounded2 := sc.bounded2,
       one_le_n := sc.one_le_n, depthBound2 := sc.depthBound2.trans hTLe, hundred_le_T := hHundredLeTTwo, threshold_le_half := hTTwoLeMax,
       tPowInvPos := by positivity, power_bound := hInvPowLeInvTTwo, eps_pos := sc₂.eps_pos, tLe := hτ_le, card_le2 := hRatioPowLeLambda },
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨sc₁, ⟨hScaleOneOmegaEq, hScaleOneNEq, hScaleOneLo, hInvNLeScale⟩, hOneLeTPow, hScaleOneTau, hScaleOneAux, by rw [hScaleOneAux]; exact he1, by rw [hScaleOneFinal]; exact le_max_left _ _,
    ?_, ?_, ?_⟩
  · rw [hScaleOneFinal, mul_max_of_nonneg _ _ (by positivity)]
    refine max_le ?_ ?_
    · calc sc₂.T ^ 3 * sc.G ≤ sc₂.T ^ 10 * sc.G :=
            mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeTTwo (by norm_num)) hGNonneg
        _ ≤ sc₂.G := hInputAux
    · calc sc₂.T ^ 3 * (g.β * sc₂.T ^ (c + c₂)) = g.β * sc₂.T ^ (c + c₂ + 3) := by ring
        _ ≤ g.β ^ cF * sc₂.T ^ cF :=
            mul_le_mul (le_self_pow₀ hOneLeBeta (by omega)) (pow_le_pow_right₀ hOneLeTTwo (by omega)) (by positivity)
              (by positivity)
        _ = (g.β * sc₂.T) ^ cF := (mul_pow _ _ _).symm
        _ ≤ sc₂.G := hTransformBound
  · have := InfiniteDepthScaling.log_ratio_le_T sc₁
    rwa [hOneLeTPow] at this
  intro component2 a q _ ha hShiftCond hle hHeightBound hq
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD.trans hdc
  have hCardDLeTTwo : (Fintype.card w.D : ℝ) ≤ sc₂.T :=
    hdc.trans ((le_self_pow₀ hc1 (by norm_num)).trans (hcLarge.trans hTLe))
  have hQPos : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hLogQNonneg : 0 ≤ Real.log q :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
  have hLogQLeTTwo : Real.log q ≤ sc₂.T := le_trans (le_mul_of_one_le_left hLogQNonneg hOneLeCardD) hq
  have hYNonneg : 0 ≤ sc.Y := by linarith [InfiniteDepthScaling.seven_le_Y sc]
  have hq' : (q : ℝ) ≤ Real.exp sc₁.T := by rw [hOneLeTPow]; exact (Real.log_le_iff_le_exp hQPos).1 hLogQLeTTwo
  have hScaledYPowLeQ : sc₁.Y ^ sc₁.n * ((extendedGrid g sc.T).β * sc₁.T) ^ c ≤ q := by
    rw [hInvNLeScale, hScaleOneNEq, hOneLeTPow]
    show sc.Y ^ sc.n * (g.β * sc₂.T) ^ c ≤ q
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaTTwo (by omega)) (pow_nonneg hYNonneg _)) hHeightBound
  have hTTwoPowLeTPow : sc₂.T ^ c ≤ sc.T ^ c' := by rw [hTTwoPow]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hζ : (sc.T ^ c')⁻¹ ≤ (sc₂.T ^ c)⁻¹ := inv_anti₀ (by positivity) hTTwoPowLeTPow
  have hW : w.HasWitnessAtScale c sc₁ (extendedGrid g sc.T) sc₁.T := by
    simp only [Setup2.HasWitnessAtScale, GridSizeBounds, hOneLeTPow, hScaleOneLo, hScaleOneOmegaEq, hInvNLeScale]
    refine ⟨⟨hK2, hSqAux, hTTwoPowLeTPow.trans hTPowLeBeta, (hBetaTTwoPowLe c).trans ((pow_le_pow_right₀ hOneLeBetaMulT (by omega)).trans hBetaLeLo),
      (hBetaTTwoPowLe c).trans ((pow_le_pow_right₀ hOneLeBetaMulT (by omega)).trans hLatticeMul), hLoBound, ?_, hYBound⟩,
      Setup2.HasVanishingLift.mono w hζ hSizeCond, hcLarge.trans hTLe⟩
    intro P hP
    obtain ⟨h1, h2⟩ := hThin P hP
    exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩
  obtain ⟨ζ⟩ := hc w component2 sc₁ (extendedGrid g sc.T) hW a q (by rw [hScaleOneNEq]; exact ha) hShiftCond hle hScaledYPowLeQ hq'
  have he : (sc₁.T ^ (c₂ + 10))⁻¹ ≤ sc₁.e := le_of_eq (by rw [hOneLeTPow, hScaleOneAux])
  have hτ : sc₁.τ ≤ (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹ := by
    rw [hScaleOneTau, hOneLeTPow, show 4 * (c₂ + 10) + 4 = 4 * c₂ + 44 by ring]; exact hInnerRight
  have hTTwoPowLeBetaPow : sc₂.T ^ c ≤ g.β * sc₂.T ^ (c + c₂) :=
    (pow_le_pow_right₀ hOneLeTTwo (by omega)).trans (le_mul_of_one_le_left (by positivity) hOneLeBeta)
  obtain ⟨hScaleOneMonoLeft, hScaleOneMonoRight⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono w ζ (R' := sc₁.G) (B' := sc₁.G) (e' := sc₁.e) (τ' := sc₁.τ)
    (ε' := sc₁.e) (by rw [hOneLeTPow, hScaleOneFinal]; exact le_max_of_le_right hTTwoPowLeBetaPow)
    (by rw [hOneLeTPow, hScaleOneFinal]; exact le_max_of_le_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hOneLeTTwo (by omega)) hBetaPos.le)) he hτ he
  obtain ⟨hScaleTwoMonoLeft, hScaleTwoMonoRight⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono w ζ (R' := sc₂.T ^ (c + c₂)) (B' := g.β * sc₂.T ^ (c + c₂))
    (e' := sc₁.e) (τ' := (sc₁.T ^ (4 * (c₂ + 10) + 4))⁻¹) (ε' := sc₁.e)
    (by rw [hOneLeTPow]; exact pow_le_pow_right₀ hOneLeTTwo (by omega))
    (by rw [hOneLeTPow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeTTwo (by omega)) hBetaPos.le) he le_rfl he
  have hBetaTTwoPowLeLo : (g.β * sc₂.T) ^ c₂ ≤ sc.lo := by rw [← hlo]; exact hLoSqBound
  have hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc₁.lo := by
    intro m μ hμ
    obtain ⟨i, hi, hMuMemTensor⟩ : ∃ i < (extendedGrid g sc.T).K, μ ∈ (extendedGrid g sc.T).windowBand i := by
      by_contra hNonzero
      push_neg at hNonzero
      exact hμ (hShiftCond.2 m μ hNonzero)
    obtain ⟨hMuLeft, hMuRight⟩ := hMuMemTensor
    rw [hScaleOneLo]
    refine ⟨?_, ?_⟩
    · have e1 : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by have := g.eta_pos; positivity)
      calc (1 : ℝ) < g.β := hOneLtBeta
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hBetaPos.le e1
        _ < μ := hMuLeft
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := hMuRight
        _ ≤ g.β * sc₂.T := mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.succ_le_of_lt hi) g.eta_pos.le)).trans hSqAux) hBetaPos.le
        _ < (g.β * sc₂.T) ^ c₂ := lt_self_pow₀ hOneLtBetaTTwo (by omega)
        _ ≤ sc.lo := hBetaTTwoPowLeLo
  have hTenCardDYPowLeTauQ : 10 * (Fintype.card w.D : ℝ) * sc₁.Y ^ sc₁.n ≤ sc₁.τ * q := by
    rw [hInvNLeScale, hScaleOneNEq, hScaleOneTau]
    have hTenCardDBetaLePow : 10 * (Fintype.card w.D : ℝ) * g.β ≤ (g.β * sc₂.T) ^ (c + c₂) := by
      have hTenLeBetaTTwo : 10 ≤ g.β * sc₂.T := by
        have := le_mul_of_one_le_left hTTwoPos.le hOneLeBeta
        linarith
      calc 10 * (Fintype.card w.D : ℝ) * g.β ≤ 10 * sc₂.T * g.β := by gcongr
        _ = 10 * (g.β * sc₂.T) := by ring
        _ ≤ (g.β * sc₂.T) * (g.β * sc₂.T) := mul_le_mul_of_nonneg_right hTenLeBetaTTwo (by positivity)
        _ = (g.β * sc₂.T) ^ 2 := by ring
        _ ≤ (g.β * sc₂.T) ^ (c + c₂) := pow_le_pow_right₀ hOneLeBetaTTwo (by omega)
    calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n
        = g.β⁻¹ * (10 * (Fintype.card w.D : ℝ) * g.β) * sc.Y ^ sc.n := by field_simp
      _ ≤ g.β⁻¹ * (g.β * sc₂.T) ^ (c + c₂) * sc.Y ^ sc.n := by gcongr
      _ = g.β⁻¹ * (sc.Y ^ sc.n * (g.β * sc₂.T) ^ (c + c₂)) := by ring
      _ ≤ sc₂.τ * q := mul_le_mul hInnerLeft hHeightBound (by positivity) sc₂.eps_pos.le
  refine ⟨{ toRationalApproximantFamily := hScaleOneMonoLeft, supported4 := by rw [hScaleOneOmegaEq]; exact ZeroEstimates.Field.Quantitative2.Setup2.HasVanishingLift.supported4 w hSizeCond,
            toBoundedStep := by rw [hScaleOneNEq]; exact ha, le_one := hle, supp := hsupp, «hat» := hTenCardDYPowLeTauQ,
            q_le := by rw [hOneLeTPow]; exact hq }, fun X hX => ?_⟩
  show w.PathApproximation (hScaleOneMonoLeft.Y X) (sc₂.T ^ (c + c₂)) (g.β * sc₂.T ^ (c + c₂)) sc₁.e
  rw [hScaleOneMonoRight, ← hScaleTwoMonoRight]
  exact hScaleTwoMonoLeft.approx X hX

end ZeroEstimates.Field.Quantitative2.LowerBound
