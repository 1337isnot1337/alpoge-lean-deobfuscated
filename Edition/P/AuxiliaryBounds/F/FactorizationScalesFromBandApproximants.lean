/- Reading edition
Constructs auxiliary scales with parameters T³ and 2T and uses band approximants to obtain
factorization data for bounded rectangle families.
-/

module

public import P.AuxiliaryBounds.B.BandApproximantHypotheses
public import P.AuxiliaryBounds.S.ScaledTowerProfiles
public import P.AuxiliaryBounds.W.WeightedRowMixturesOfConeInput
public import P.AuxiliaryBounds.S.ScaledBoxSumCombination
public import P.AuxiliaryBounds.M.MonotonicityOfEncodingAndApproximants
public import P.AuxiliaryBounds.A.AuxiliaryIntegerScaleSelection
public import P.AuxiliaryBounds.W.WideScaleParameterEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

structure FactorizationScaleData (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {σ : Type} [Fintype σ] [DecidableEq σ]
    (S : σ → RectangleRepresentation g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)] (J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep)
    (P : Nat.Primes) (s : σ → ℝ) (cS : ℕ) where
  sc' : InfiniteDepthScaling
  scale10 : InfiniteDepthScaling
  hParamsEq2 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  hBalance7 : ScalingGridBounds cS sc' g
  hFieldsEq : scale10.ω = sc.ω ∧ scale10.n = sc.n ∧ scale10.lo = sc.lo ∧ scale10.Y = sc.Y ∧ scale10.T = 2 * sc.T
  e'' : scale10.e = (sc.T ^ 30)⁻¹
  τ'' : scale10.τ ≤ sc.τ ∧ scale10.τ ≤ sc'.τ ∧ scale10.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ scale10.G ∧ sc'.G ≤ scale10.G
  h : ℕ
  D : σ → ℕ
  hU2 : σ → ℕ
  hNeZero31 : NeZero h
  instNeZero : ∀ α, NeZero (D α)
  hNeZero23 : ∀ α, NeZero (hU2 α)
  hNeZeroProd : ∀ α, NeZero (D α * h ^ 2)
  hTPowLe16 : sc.T ^ 40 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 40
  hDivMulLe3 : ∀ α, (hU2 α : ℝ) * sc.T ^ 40 ≤ q α
  hQLe15 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 262)
  hScaledDLeQ : ∀ α, (P : ℝ) * h * D α * sc.T ^ 41 ≤ q α
  hLogQLower4 : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  hDLower5 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  hDScaledLe : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ hU2 α
  hProdLe9 : ∀ α, 4 * (P : ℝ) * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * hU2 α
  hLogSumLe4 : ∑ α, (Real.log (hU2 α) + Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  hTauD : ∀ α, 4 * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  frameData5 : ∀ α, @Setup2.VanishingWeights w scale10 (hU2 α) (hNeZero23 α) (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0)
  excluded : ∀ α, @Setup2.VanishingWeights w scale10 (D α * h ^ 2) (hNeZeroProd α)
    (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1)
  hTransfer41 : ∀ (U' : ∀ α, SampleDomain → ZMod (hU2 α)) (Y' : ∀ α, SampleDomain → ZMod (D α * h ^ 2)),
    (∀ α, @Uniform2 _ (@ZMod.fintype _ (hNeZero23 α)) (U' α)) →
    (∀ α, @Uniform2 _ (@ZMod.fintype _ (hNeZeroProd α)) (Y' α)) →
    w.IsGoodCombinedPoint sc' (fun k : σ ⊕ σ => k.elim
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc'.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => lift2 (U' α)) (fun α => lift2 (Y' α)))
      (coneSum Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (frameData5 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (excluded α).Y (Y' α)))
  firstMap : ∀ α, w.VanishingWeights scale10 (q α) (S α).toBoundedStep
  spec2 : ∀ α, (firstMap α).Y = (J α).Y

attribute [instance] FactorizationScaleData.hNeZero31 FactorizationScaleData.instNeZero FactorizationScaleData.hNeZero23 FactorizationScaleData.hNeZeroProd

abbrev FactorizationScaleData.ResidueSpace {w : Setup2} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ : Type} [Fintype σ] [DecidableEq σ]
    {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep}
    {P : Nat.Primes} {s : σ → ℝ} {cS : ℕ} (ST : FactorizationScaleData w sc g S hi q J P s cS) : Type :=
  (∀ α : σ, ZMod (ST.hU2 α)) × (∀ _ : σ, ZMod (ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h) × (∀ α : σ, ZMod (ST.D α))


open WideScaleEstimates

private theorem exists_vanishing_weights_of_approximant (w : Setup2) (sc : InfiniteDepthScaling) {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} {R B e τ ε : ℝ}
    (ζ : w.RationalApproximantFamily sc.ω q sc.n a R B e τ ε) (hR : R ≤ sc.G) (hB : B ≤ sc.G) (he : e ≤ sc.e) (hτ : sc.τ ≤ τ)
    (hε : ε ≤ sc.e) (hs : IsDecreasingProfile sc.n a) (hl : ∀ m μ, a m μ ≤ 1)
    (hsupp : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hModulusLower2 : 10 * sc.Y ^ sc.n ≤ sc.τ * q)
    (hLogBound28 : Real.log q ≤ sc.T) : ∃ J : w.VanishingWeights sc q a, J.Y = ζ.Y := by
  obtain ⟨ζ', h⟩ := ζ.mono w hR hB he hτ hε
  exact ⟨⟨ζ', hs, hl, hsupp, hModulusLower2, hLogBound28⟩, h⟩

private def cubedParameterScale (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := sc.T ^ 3
  e := (sc.T ^ (3 * cS + 3))⁻¹
  τ := (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹
  G := (g.β * sc.T) ^ (2 * ch + 3 * cS + 40)
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (self_le_cube sc.hundred_le_T)
  hundred_le_T := (sc.hundred_le_T).trans (self_le_cube sc.hundred_le_T)
  threshold_le_half := by
    have := (two_mul_and_cube_le_scaled_pow sc.hundred_le_T hβ (2 * ch + 3 * cS + 37)).2
    rwa [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
  tPowInvPos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _)
  power_bound := inv_pow_le_inv_cube sc.hundred_le_T cS
  eps_pos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _)
  tLe := inv_pow_le_scaled_inv_fourth sc.hundred_le_T cS
  card_le2 := hΛ

private def doubledParameterScale (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (cS ch : ℕ) (hβ : 1 ≤ g.β)
    (hΛ : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ) : InfiniteDepthScaling where
  ω := sc.ω
  n := sc.n
  T := 2 * sc.T
  e := (sc.T ^ 30)⁻¹
  τ := min sc.τ (sc.T ^ (12 * cS + 130))⁻¹
  G := max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40))
  lo := sc.lo
  Y := sc.Y
  bounded2 := sc.bounded2
  one_le_n := sc.one_le_n
  depthBound2 := sc.depthBound2.trans (by linarith [sc.hundred_le_T])
  hundred_le_T := by linarith [sc.hundred_le_T]
  threshold_le_half := by
    have := (two_mul_and_cube_le_scaled_pow sc.hundred_le_T hβ (2 * ch + 3 * cS + 37)).1
    rw [show 2 * ch + 3 * cS + 37 + 3 = 2 * ch + 3 * cS + 40 by ring] at this
    exact this.trans (le_max_right _ _)
  tPowInvPos := inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _)
  power_bound := (inv_pow_thirty_and_fourth_bounds sc.hundred_le_T cS).1
  eps_pos := lt_min sc.eps_pos (inv_pos.2 (pow_pos (by linarith [sc.hundred_le_T]) _))
  tLe := (min_le_right _ _).trans (inv_pow_thirty_and_fourth_bounds sc.hundred_le_T cS).2
  card_le2 := hΛ




theorem exists_factorization_scale_data (hH : BandApproximantExists) (cS : ℕ) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep) (P : Nat.Primes), (P : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (FactorizationScaleData w sc g S hi q J P s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * ch + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + ch + 1000, ?_⟩
  intro w sc g hApply σ _ _ hcard S hFinite hi hSAux q _ hq hLogQBound J P hP s hs
  obtain ⟨⟨he, hErrorAux⟩, hW⟩ := hApply
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have hBetaTRatioPowLeLambda : ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ := scaled_ratio_pow_twenty_le_lambda hT hβ hW.2.2.2.2.1
  have hMaxGRatioPowLeLambda : (max sc.G ((g.β * sc.T) ^ (2 * ch + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    max_ratio_pow_twenty_le_lambda hT hβ hW.2.2.2.2.1 sc.card_le2 sc.tPowInvPos he (by linarith [sc.threshold_le_half])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.beta_pos (by linarith)).le.trans h.1
  have hSLeBetaT3 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (self_le_cube hT) g.beta_pos.le)
  have hWideScaleCh : GridSizeBounds ch sc g sc.T := wideScaleParameters_mono_exponent hW (by omega)
  obtain ⟨h, hTPowFortyLeH, hHLeTwoTPowForty⟩ : ∃ h : ℕ, sc.T ^ 40 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 40 :=
    ⟨⌈sc.T ^ 40⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 40 by positivity)
      have := one_le_pow₀ (n := 40) h1
      linarith⟩
  obtain ⟨numerator, quotFloor, hQuotientBounds⟩ : ∃ numerator quotFloor : σ → ℕ, ∀ α, 1 ≤ numerator α ∧ 1 ≤ quotFloor α ∧
      (quotFloor α : ℝ) * sc.T ^ 40 ≤ q α ∧ (q α : ℝ) ≤ 2 * numerator α * sc.T ^ (12 * cS + 262) ∧
      (P : ℝ) * h * numerator α * sc.T ^ 41 ≤ q α ∧ sc.n * g.K * g.η ≤ Real.log (q α) ∧
      sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ ((numerator α * h ^ 2 : ℕ) : ℝ) ∧
      ((numerator α * h ^ 2 : ℕ) : ℝ) * (sc.T ^ 3) ^ cS ≤ quotFloor α ∧
      4 * (P : ℝ) * ((numerator α * h ^ 2 : ℕ) : ℝ) ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * quotFloor α ∧
      4 * sc.Y ^ sc.n ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ * ((numerator α * h ^ 2 : ℕ) : ℝ) ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (quotFloor α : ℝ) ∧ (quotFloor α : ℝ) ≤ Real.exp sc.T ∧
      sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((numerator α * h ^ 2 : ℕ) : ℝ) ∧
      ((numerator α * h ^ 2 : ℕ) : ℝ) ≤ Real.exp sc.T ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * quotFloor α ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * ((numerator α * h ^ 2 : ℕ) : ℝ) ∧
      10 * sc.Y ^ sc.n ≤ min sc.τ (sc.T ^ (12 * cS + 130))⁻¹ * q α ∧
      Real.log (quotFloor α) ≤ sc.T ∧ Real.log ((numerator α * h ^ 2 : ℕ) : ℝ) ≤ sc.T := by
    have hOneLeYPowN : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (wideScaleParameters_T_le_Y hW (by omega)))
    have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast P.2.one_lt.le
    have hBoundsAtAlpha := fun α => exists_auxiliary_integer_scales (ch := ch) (cS := cS) hT hW.2.2.1 hOneLeYPowN (hq α) (hLogQBound α) hP1 hP hErrorAux hTPowFortyLeH hHLeTwoTPowForty
    choose numerator quotFloor hQuotientBounds using hBoundsAtAlpha
    refine ⟨numerator, quotFloor, fun α => ?_⟩
    obtain ⟨a1, a2, a3, hQuotientEstimate, hNumeratorEstimate, hCombinedConditions⟩ := hQuotientBounds α
    exact ⟨a1, a2, a3, hQuotientEstimate, hNumeratorEstimate, mul_K_eta_le_log_modulus hW (by omega) (hq α), hCombinedConditions⟩
  have hLogSumLeTCube : ∑ α, (Real.log (quotFloor α) + Real.log ((numerator α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_add_le_cube hT hcard _ _ (fun α => (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (fun α => (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hNeZero31 : NeZero h := ⟨by have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) hTPowFortyLeH; exact_mod_cast (show (h:ℝ) ≠ 0 by linarith)⟩
  have instNeZero : ∀ α, NeZero (numerator α) := fun α => ⟨by have := (hQuotientBounds α).1; omega⟩
  have hNeZero23 : ∀ α, NeZero (quotFloor α) := fun α => ⟨by have := (hQuotientBounds α).2.1; omega⟩
  have hNeZeroProd : ∀ α, NeZero (numerator α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (instNeZero α).out (pow_ne_zero _ hNeZero31.out)⟩
  have hst : ∀ α (k : ℕ), IsDecreasingProfile sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k) ∧
      g.IsBandConstant (scaledTowerProfile g (S α) (hi α) (s α) P (s α) k) ∧
      ∀ m μ, scaledTowerProfile g (S α) (hi α) (s α) P (s α) k m μ ≤ 1 :=
    fun α k => scaledTowerProfile_props sc.n g P (S α) (hi α) (hFinite α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, scaledTowerProfile g (S α) (hi α) (s α) P (s α) k m μ ≠ 0 → 1 < μ ∧ μ < sc.lo := by
    have hBetaT2 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ hBetaT2.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => bandConstant_support_between (hst α k).2.1 hβ hW.2.1 hlo
  have hZeroSlotCondition : ∀ α, w.RationalApproximantFamily sc.ω (quotFloor α) sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g hWideScaleCh _ (quotFloor α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.1
      (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.1).some
  have hOneSlotCondition : ∀ α, w.RationalApproximantFamily sc.ω (numerator α * h ^ 2) sc.n (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w sc g hWideScaleCh _ (numerator α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2
      (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.1 (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set initialScale := cubedParameterScale sc g cS ch hβ hBetaTRatioPowLeLambda with hValueOne
  set weightScale := doubledParameterScale sc g cS ch hβ hMaxGRatioPowLeLambda with hDegSqLe
  have hGBounds : sc.T ^ ch ≤ weightScale.G ∧ g.β * sc.T ^ ch ≤ weightScale.G := by
    have hBetaT2 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans hBetaT2
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) hBetaT2 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * ch + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) hBetaT2 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have hEInvLe : (sc.T ^ (3 * cS + 30))⁻¹ ≤ weightScale.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : weightScale.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have hZeroWeightsExist : ∀ α, ∃ frameData5 : w.VanishingWeights weightScale (quotFloor α) (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0), frameData5.Y = (hZeroSlotCondition α).Y :=
    fun α => exists_vanishing_weights_of_approximant w weightScale (hZeroSlotCondition α) hGBounds.1 hGBounds.2 hEInvLe hτ2 hEInvLe (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have hOneWeightsExist : ∀ α, ∃ excluded : w.VanishingWeights weightScale (numerator α * h ^ 2) (scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1),
      excluded.Y = (hOneSlotCondition α).Y :=
    fun α => exists_vanishing_weights_of_approximant w weightScale (hOneSlotCondition α) hGBounds.1 hGBounds.2 hEInvLe hτ2 hEInvLe (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (((hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (by
        show sc.T ≤ 2 * sc.T; linarith))
  have hWeightsPreserveY : ∀ α, ∃ J' : w.VanishingWeights weightScale (q α) (S α).toBoundedStep, J'.Y = (J α).Y := fun α =>
    (J α).of_le_params w rfl rfl rfl rfl (by show sc.T ≤ 2 * sc.T; linarith)
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (hQuotientBounds α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  choose frameData5 hDef4 using hZeroWeightsExist
  choose excluded hEqn2 using hOneWeightsExist
  choose firstMap hSpec14 using hWeightsPreserveY
  refine ⟨{
    sc' := initialScale
    scale10 := weightScale
    hParamsEq2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    hBalance7 := ?_
    hFieldsEq := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := numerator
    hU2 := quotFloor
    hNeZero31 := hNeZero31
    instNeZero := instNeZero
    hNeZero23 := hNeZero23
    hNeZeroProd := hNeZeroProd
    hTPowLe16 := hTPowFortyLeH
    h_le := hHLeTwoTPowForty
    hDivMulLe3 := fun α => (hQuotientBounds α).2.2.1
    hQLe15 := fun α => (hQuotientBounds α).2.2.2.1
    hScaledDLeQ := fun α => (hQuotientBounds α).2.2.2.2.1
    hLogQLower4 := fun α => (hQuotientBounds α).2.2.2.2.2.1
    hDLower5 := fun α => (hQuotientBounds α).2.2.2.2.2.2.1
    hDScaledLe := fun α => (hQuotientBounds α).2.2.2.2.2.2.2.1
    hProdLe9 := fun α => (hQuotientBounds α).2.2.2.2.2.2.2.2.1
    hLogSumLe4 := hLogSumLeTCube
    hTauD := fun α => (hQuotientBounds α).2.2.2.2.2.2.2.2.2.1
    frameData5 := frameData5
    excluded := excluded
    hTransfer41 := ?_
    firstMap := firstMap
    spec2 := hSpec14 }⟩
  · refine ⟨⟨?_, ?_⟩, wideScaleParameters_cube hW (by omega)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim quotFloor (fun α => numerator α * h ^ 2)
    let combinedFunctions : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (s α) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) hNeZero23 hNeZeroProd k
    let hCombinedCondition : ∀ k, w.RationalApproximantFamily initialScale.ω (qq k) initialScale.n (combinedFunctions k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.RationalApproximantFamily initialScale.ω (qq k) initialScale.n (combinedFunctions k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) hZeroSlotCondition hOneSlotCondition k
    let combinedResidues : ∀ k, SampleDomain → ZMod (qq k) := fun k => Sum.rec (motive := fun k => SampleDomain → ZMod (qq k)) U' Y' k
    have hNondegFamily : ∀ k, Uniform2 (combinedResidues k) := fun k => Sum.rec (motive := fun k => Uniform2 (combinedResidues k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have hBetaT3Pos : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one hBetaT3Pos).2 (hSLeBetaT3 α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have hCardScaleEstimate := wide_scale_size_and_error_bounds (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hW.2.2.2.2.1 (by omega)
      (by push_cast; linarith)
    have key := w.isGoodCombinedPoint_scaledBoxSum initialScale hCombinedCondition (fun k => Sum.rec (motive := fun k => IsDecreasingProfile sc.n (combinedFunctions k))
      (fun α => (hst α 0).1) (fun α => (hst α 1).1) k) combinedResidues hNondegFamily cc hcc hN (by omega) (one_le_pow₀ (by linarith))
      (by positivity) (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) hCardScaleEstimate.1 le_rfl hCardScaleEstimate.2.1 hCardScaleEstimate.2.2.1 hCardScaleEstimate.2.2.2.1 hCardScaleEstimate.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * initialScale.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * initialScale.T) 1)) = (fun k m μ => cc k * combinedFunctions k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (smul_scaledTowerProfile g _ _ _ (hs0 α) hBetaT3Pos 0 m μ).symm
      | inr α => exact (smul_scaledTowerProfile g _ _ _ (hs0 α) hBetaT3Pos 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => lift2 (U' α)) (fun α => lift2 (Y' α))) = (fun k => lift2 (combinedResidues k)) := by
      funext k; cases k <;> rfl
    have hFamilyEq : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * initialScale.T)).toNNReal • (frameData5 α).Y (U' α))
        (fun α => (s α / (g.β * initialScale.T)).toNNReal • (excluded α).Y (Y' α))) = (fun k => cc k • (hCombinedCondition k).Y (combinedResidues k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (frameData5 α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (hZeroSlotCondition α).Y (U' α)
        rw [hDef4]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (excluded α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (hOneSlotCondition α).Y (Y' α)
        rw [hEqn2]
    rw [e1, e2, hFamilyEq]
    exact key

end ZeroEstimates
