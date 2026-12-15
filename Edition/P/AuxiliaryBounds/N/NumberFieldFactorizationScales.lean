/- Reading edition
Packages auxiliary scales and factorization bounds for number field rectangle families and
derives their existence from band approximants under quantitative size hypotheses.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.G.GaloisProfileSumsAndResidueLifts
public import P.AuxiliaryBounds.S.ScaledTowerProfiles
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.C.CombinedPointWeightedSums
public import P.AuxiliaryBounds.S.ScaleUpgradeParameterArithmetic
public import P.AuxiliaryBounds.S.ScaleConventionUpgrades

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure FactorizationScaleData (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (component2 : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → RectangleRepresentation g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep) (p : Place2 L) (s : σ → ℝ) (cS : ℕ) where
  sc' : InfiniteDepthScaling
  scale10 : InfiniteDepthScaling
  hParamsEq2 : sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ 3
  hGood6 : w.HasBalancedWitness cS sc' g
  hFieldsEq : scale10.ω = sc.ω ∧ scale10.n = sc.n ∧ scale10.lo = sc.lo ∧ scale10.Y = sc.Y ∧ scale10.T = 2 * sc.T
  e'' : scale10.e = (sc.T ^ 30)⁻¹
  τ'' : scale10.τ ≤ sc.τ ∧ scale10.τ ≤ sc'.τ ∧ scale10.τ ≤ (sc.T ^ 40)⁻¹ ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹
  G'' : sc.G ≤ scale10.G ∧ sc'.G ≤ scale10.G
  h : ℕ
  D : σ → ℕ
  hU2 : σ → ℕ
  hNeZeroH : NeZero h
  instNeZero : ∀ α, NeZero (D α)
  hNeZero23 : ∀ α, NeZero (hU2 α)
  hNeZeroProd : ∀ α, NeZero (D α * h ^ 2)
  hTPowLe15 : sc.T ^ 41 ≤ h
  h_le : (h : ℝ) ≤ 2 * sc.T ^ 41
  hFloorMul : ∀ α, (hU2 α : ℝ) * sc.T ^ 41 ≤ q α
  hQLe15 : ∀ α, (q α : ℝ) ≤ 2 * D α * sc.T ^ (12 * cS + 265)
  hScaledDLeQ2 : ∀ α, sc.T ^ 3 * (h : ℝ) * D α * sc.T ^ 41 ≤ q α
  hLogQ6 : ∀ α, sc.n * g.K * g.η ≤ Real.log (q α)
  hSizeLower7 : ∀ α, sc'.Y ^ sc'.n * (g.β * sc'.T) ^ cS ≤ ((D α * h ^ 2 : ℕ) : ℝ)
  hSizeMulLe : ∀ α, ((D α * h ^ 2 : ℕ) : ℝ) * sc'.T ^ cS ≤ hU2 α
  hSizeLe11 : ∀ α, 4 * sc.T ^ 3 * ((D α * h ^ 2 : ℕ) : ℝ) ≤ sc'.τ * hU2 α
  hLogSumLe4 : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (hU2 α) +
    (Fintype.card w.D : ℝ) * Real.log ((D α * h ^ 2 : ℕ) : ℝ)) ≤ sc'.T
  hYPowLe2 : ∀ α, 4 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * ((D α * h ^ 2 : ℕ) : ℝ)
  frameData5 : ∀ α, @Setup2.VanishingWeights L _ _ _ w scale10 component2 (hU2 α) (hNeZero23 α)
    (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
  excluded : ∀ α, @Setup2.VanishingWeights L _ _ _ w scale10 component2 (D α * h ^ 2) (hNeZeroProd α)
    (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
  hTransfer22 : ∀ (U' : ∀ α, SampleDomain → ResidueVector w.D (hU2 α)) (Y' : ∀ α, SampleDomain → ResidueVector w.D (D α * h ^ 2)),
    (∀ α, @Uniform2 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (hNeZero23 α)) (U' α)) →
    (∀ α, @Uniform2 _ (@Pi.instFintype _ _ _ _ fun _ => @ZMod.fintype _ (hNeZeroProd α)) (Y' α)) →
    w.IsGoodCombinedPoint sc' (singleConjugateProfile component2 fun k : σ ⊕ σ => k.elim
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * sc'.T) 1))
      (fun k : σ ⊕ σ => k.elim (fun α => w.galoisIntegerLift 1 (U' α)) (fun α => w.galoisIntegerLift 1 (Y' α)))
      (coneSum Finset.univ fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (frameData5 α).Y (U' α))
        (fun α => (s α / (g.β * sc'.T)).toNNReal • (excluded α).Y (Y' α)))
  firstMap : ∀ α, w.VanishingWeights scale10 component2 (q α) (S α).toBoundedStep
  spec2 : ∀ α, (firstMap α).Y = (J α).Y

attribute [instance] FactorizationScaleData.hNeZeroH FactorizationScaleData.instNeZero FactorizationScaleData.hNeZero23 FactorizationScaleData.hNeZeroProd

abbrev FactorizationScaleData.ResidueSpace {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {component2 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ]
    [DecidableEq σ] {S : σ → RectangleRepresentation g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep} {p : Place2 L} {s : σ → ℝ} {cS : ℕ}
    (ST : FactorizationScaleData w sc g component2 S hi q J p s cS) : Type :=
  (∀ α : σ, ResidueVector w.D (ST.hU2 α)) × (∀ _ : σ, ResidueVector w.D (ST.h ^ 2)) × (∀ _ : σ, ResidueVector w.D ST.h) ×
    (∀ α : σ, ResidueVector w.D (ST.D α))

open WideScaleEstimates ScaleUpgrade

theorem exists_factorization_scale_data (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hH : BandApproximantExists L) (cS : ℕ) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasBalancedWitness c sc g → ∀ (component2 : L ≃ₐ[ℚ] L),
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card σ : ℝ) ≤ sc.T →
    ∀ (S : σ → RectangleRepresentation g), (∀ α i, (S α).f i ≤ sc.n) → ∀ (hi : σ → ℝ), (∀ α, (S α).ImportedBelow (hi α)) →
    ∀ (q : σ → ℕ) [∀ α, NeZero (q α)], (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q α) →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ (J : ∀ α, w.VanishingWeights sc component2 (q α) (S α).toBoundedStep) (p : Place2 L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
      Nonempty (FactorizationScaleData w sc g component2 S hi q J p s cS) := by
  obtain ⟨ch, hch⟩ := hH (3 * cS + 30)
  refine ⟨20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4, ?_⟩
  intro w sc g hApply component2 σ _ _ hcard S hFinite hi hSAux q _ hq hLogQBound J p _hP s hs
  obtain ⟨⟨⟨he, hEUpper⟩, hW⟩, hW2⟩ := id hApply
  have hNondeg : w.HasVanishingLift sc.ω ⌊sc.lo⌋₊ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4))⁻¹ := hW2.2.1
  have hDPowLeT : w.supportedSet ^ 10 ≤ sc.T := hW2.2.2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have h1 : (1 : ℝ) ≤ sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ h1).trans hW.2.2.1
  have hWideParams : GridSizeBounds (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000) sc g sc.T := ZeroEstimates.WideScaleEstimates.wideScaleParameters_mono_exponent hW (by omega)
  have hWideParamsThree : GridSizeBounds (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) sc g sc.T := ZeroEstimates.WideScaleEstimates.wideScaleParameters_mono_exponent hW (by omega)
  have hRatioPowLeLambda : ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) / (sc.T ^ (3 * cS + 3))⁻¹) ^ 20 ≤ sc.ω.Λ :=
    scaled_ratio_pow_twenty_le_lambda (ch := ch + 2) hT hβ hWideParams.2.2.2.2.1
  have hELeInvTPow : sc.e ≤ (sc.T ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have hMaxRatioLeLambda : (max sc.G ((g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40)) / (sc.T ^ 30)⁻¹) ^ 20 ≤ sc.ω.Λ :=
    max_ratio_pow_twenty_le_lambda (ch := ch + 2) hT hβ hWideParams.2.2.2.2.1 sc.card_le2 sc.tPowInvPos hELeInvTPow (by linarith [sc.threshold_le_half])
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | h
    · exact h.ge
    · exact (div_pos g.beta_pos (by linarith)).le.trans h.1
  have hSLeBetaT3 : ∀ α, s α ≤ g.β * sc.T ^ 3 := fun α => by
    rcases hs α with h | h
    · rw [h]; positivity
    · exact h.2.trans (mul_le_mul_of_nonneg_left (self_le_cube hT) g.beta_pos.le)
  have hControlled : w.HasWitnessAtScale ch sc g sc.T := Setup2.HasWitnessAtScale.mono_exponent w hW2 h1 (by omega)
  have hOneLeCardD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.one_le_card_index
  have hCardDNonneg : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by linarith
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hDNonneg : 0 ≤ w.supportedSet := by linarith
  have hDLeT : w.supportedSet ≤ sc.T := by
    rcases le_total w.supportedSet 1 with h | h
    · linarith
    · exact (le_self_pow₀ h (by norm_num : (10 : ℕ) ≠ 0)).trans hDPowLeT
  have hCardLeT : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans hDLeT
  have hOneLeYPowN : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (h1.trans (wideScaleParameters_T_le_Y hW (by omega)))
  have hOneLeCardY : 1 ≤ (Fintype.card w.D : ℝ) * sc.Y ^ sc.n := one_le_mul_of_one_le_of_one_le hOneLeCardD hOneLeYPowN
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ h1
  have hQLower : ∀ α, (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) ≤ q α := fun α => by
    have hCardLeBetaT : (Fintype.card w.D : ℝ) ≤ g.β * sc.T := hCardLeT.trans (le_mul_of_one_le_left (by linarith) hβ)
    calc (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3)
        = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (Fintype.card w.D : ℝ) := by ring
      _ ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 3) * (g.β * sc.T) :=
        mul_le_mul_of_nonneg_left hCardLeBetaT (by positivity)
      _ = sc.Y ^ sc.n * (g.β * sc.T) ^ (20 * (2 * (ch + 2) + 3 * cS + 40) + 60 * cS + (12 * cS + 262) + (ch + 2) + 1000 + 4) := by ring
      _ ≤ q α := hq α
  have hOneLeQ : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have hLogQLeT : ∀ α, Real.log (q α) ≤ sc.T := fun α =>
    (le_mul_of_one_le_left (Real.log_nonneg (hOneLeQ α)) hOneLeCardD).trans (hLogQBound α)
  obtain ⟨h, hTPowLeH, hHLeTwoTPow⟩ : ∃ h : ℕ, sc.T ^ 41 ≤ h ∧ (h : ℝ) ≤ 2 * sc.T ^ 41 :=
    ⟨⌈sc.T ^ 41⌉₊, Nat.le_ceil _, by
      have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ sc.T ^ 41 by positivity)
      have := one_le_pow₀ (n := 41) h1
      linarith⟩
  have hQuotients := fun α => exists_scale_quotients (ch := ch + 2) (cS := cS) (P := sc.T ^ 3) hT hWideParamsThree.2.2.1 hOneLeCardY (hQLower α)
    (hLogQLeT α) le_rfl hEUpper hTPowLeH hHLeTwoTPow
  choose ceilQuot floorQuot hCeilSpec using hQuotients
  have hCardLogLeT : ∀ α {x : ℝ}, 0 < x → x ≤ q α → (Fintype.card w.D : ℝ) * Real.log x ≤ sc.T := fun α x hx hxq =>
    (mul_le_mul_of_nonneg_left (Real.log_le_log hx hxq) hCardDNonneg).trans (hLogQBound α)
  have hQuotPos : ∀ α, (0 : ℝ) < floorQuot α := fun α => by have := (hCeilSpec α).2.1; exact_mod_cast this
  have hFactorPos : ∀ α, (0 : ℝ) < ((ceilQuot α * h ^ 2 : ℕ) : ℝ) := fun α => by
    have hOneLeFactor : (1 : ℝ) ≤ ceilQuot α := by exact_mod_cast (hCeilSpec α).1
    have h2' : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ (le_trans (one_le_pow₀ h1) hTPowLeH)
    push_cast; nlinarith
  have hSumLogLe : ∑ α, ((Fintype.card w.D : ℝ) * Real.log (floorQuot α) + (Fintype.card w.D : ℝ) * Real.log ((ceilQuot α * h ^ 2 : ℕ) : ℝ)) ≤ sc.T ^ 3 :=
    sum_add_le_cube hT hcard _ _ (fun α => hCardLogLeT α (hQuotPos α) (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (fun α => hCardLogLeT α (hFactorPos α) (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hNeZeroH : NeZero h := ⟨by
    have : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ (by linarith)) hTPowLeH
    exact_mod_cast (show (h : ℝ) ≠ 0 by linarith)⟩
  have instNeZero : ∀ α, NeZero (ceilQuot α) := fun α => ⟨by have := (hCeilSpec α).1; omega⟩
  have hNeZero23 : ∀ α, NeZero (floorQuot α) := fun α => ⟨by have := (hCeilSpec α).2.1; omega⟩
  have hNeZeroProd : ∀ α, NeZero (ceilQuot α * h ^ 2) := fun α => ⟨Nat.mul_ne_zero (instNeZero α).out (pow_ne_zero _ hNeZeroH.out)⟩
  have hst : ∀ α (k : ℕ), IsDecreasingProfile sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      g.IsBandConstant (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ∧
      ∀ m μ, scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≤ 1 :=
    fun α k => scaledTowerProfile_props sc.n g p.1.P (S α) (hi α) (hFinite α) (hs0 α) le_rfl k
  have hsupp : ∀ α (k : ℕ) m μ, scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k m μ ≠ 0 →
      1 < μ ∧ μ < sc.lo := by
    have hBetaT2 : 1 < g.β * sc.T := by nlinarith
    have hlo : g.β * sc.T < sc.lo := by
      have h2 : g.β * sc.T < (g.β * sc.T) ^ 2 := by nlinarith
      exact h2.trans_le ((pow_le_pow_right₀ hBetaT2.le (by omega)).trans hW.2.2.2.1)
    exact fun α k => bandConstant_support_between (hst α k).2.1 hβ hW.2.1 hlo
  have hQuotLower : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ (floorQuot α : ℝ) := fun α =>
    (mul_pow_le_mul_pow_add_two hOneLeCardD (by positivity) hOneLeBetaT).trans (hCeilSpec α).2.2.2.2.2.2.2.2.2.1
  have hFactorLower : ∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ ch ≤ ((ceilQuot α * h ^ 2 : ℕ) : ℝ) := fun α =>
    (mul_pow_le_mul_pow_add_two hOneLeCardD (by positivity) hOneLeBetaT).trans (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.1
  have hQuotData : ∀ α, w.RationalApproximantFamily sc.ω component2 (floorQuot α) sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w component2 sc g hControlled _ (floorQuot α) (hst α 0).1 (hst α 0).2.1 (hst α 0).2.2 (hQuotLower α)
      (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.1).some
  have hFactorData : ∀ α, w.RationalApproximantFamily sc.ω component2 (ceilQuot α * h ^ 2) sc.n (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) (sc.T ^ ch)
      (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ :=
    fun α => (hch w component2 sc g hControlled _ (ceilQuot α * h ^ 2) (hst α 1).1 (hst α 1).2.1 (hst α 1).2.2 (hFactorLower α)
      (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.1).some
  set shiftedScale := cubedScaleConventions sc g cS (ch + 2) hβ hRatioPowLeLambda with hValueOne
  set shiftedScaleAlt := doubledScaleConventions sc g cS (ch + 2) hβ hMaxRatioLeLambda with hDegSqLe
  have hGBounds : sc.T ^ ch ≤ shiftedScaleAlt.G ∧ g.β * sc.T ^ ch ≤ shiftedScaleAlt.G := by
    have hBetaT2 : sc.T ≤ g.β * sc.T := by nlinarith
    have hb1 : 1 ≤ g.β * sc.T := h1.trans hBetaT2
    have hA : g.β * sc.T ^ ch ≤ (g.β * sc.T) ^ (ch + 1) := by
      rw [pow_succ, mul_comm _ (g.β * sc.T)]
      exact mul_le_mul (le_mul_of_one_le_right (by linarith) h1) (pow_le_pow_left₀ (by linarith) hBetaT2 ch)
        (by positivity) (by positivity)
    have hB : (g.β * sc.T) ^ (ch + 1) ≤ (g.β * sc.T) ^ (2 * (ch + 2) + 3 * cS + 40) := pow_le_pow_right₀ hb1 (by omega)
    refine ⟨le_max_of_le_right ?_, le_max_of_le_right (hA.trans hB)⟩
    exact (pow_le_pow_left₀ (by linarith) hBetaT2 ch).trans ((pow_le_pow_right₀ hb1 (by omega)).trans hB)
  have hEInvLe : (sc.T ^ (3 * cS + 30))⁻¹ ≤ shiftedScaleAlt.e :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  have hτ2 : shiftedScaleAlt.τ ≤ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ :=
    (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))
  have hOmegaValid : w.Support2 shiftedScaleAlt.ω := hNondeg.2.1
  have hTLeShiftedT : sc.T ≤ shiftedScaleAlt.T := by show sc.T ≤ 2 * sc.T; linarith
  have hQuotLift : ∀ α, ∃ frameData5 : w.VanishingWeights shiftedScaleAlt component2 (floorQuot α) (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0), frameData5.Y = (hQuotData α).Y :=
    fun α => exists_vanishing_weights_of_approximants w shiftedScaleAlt (hQuotData α) hGBounds.1 hGBounds.2 hEInvLe hτ2 hEInvLe hOmegaValid (hst α 0).1 (hst α 0).2.2 (hsupp α 0)
      (by rw [mul_assoc]; exact (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hCardLogLeT α (hQuotPos α) (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hTLeShiftedT)
  have hFactorLift : ∀ α, ∃ excluded : w.VanishingWeights shiftedScaleAlt component2 (ceilQuot α * h ^ 2) (scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1), excluded.Y = (hFactorData α).Y :=
    fun α => exists_vanishing_weights_of_approximants w shiftedScaleAlt (hFactorData α) hGBounds.1 hGBounds.2 hEInvLe hτ2 hEInvLe hOmegaValid (hst α 1).1 (hst α 1).2.2 (hsupp α 1)
      (by rw [mul_assoc]; exact (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) ((hCardLogLeT α (hFactorPos α) (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans hTLeShiftedT)
  have hJLift : ∀ α, ∃ J' : w.VanishingWeights shiftedScaleAlt component2 (q α) (S α).toBoundedStep, J'.Y = (J α).Y := fun α =>
    (J α).of_le_params w rfl rfl rfl rfl hTLeShiftedT
      (he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega)))) (le_max_left _ _) (min_le_left _ _)
      (by rw [mul_assoc]; exact (hCeilSpec α).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  choose frameData5 hDef4 using hQuotLift
  choose excluded hEqn2 using hFactorLift
  choose firstMap hSpec14 using hJLift
  refine ⟨{
    sc' := shiftedScale
    scale10 := shiftedScaleAlt
    hParamsEq2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
    hGood6 := ?_
    hFieldsEq := ⟨rfl, rfl, rfl, rfl, rfl⟩
    e'' := rfl
    τ'' := ?_
    G'' := ⟨le_max_left _ _, le_max_right _ _⟩
    h := h
    D := ceilQuot
    hU2 := floorQuot
    hNeZeroH := hNeZeroH
    instNeZero := instNeZero
    hNeZero23 := hNeZero23
    hNeZeroProd := hNeZeroProd
    hTPowLe15 := hTPowLeH
    h_le := hHLeTwoTPow
    hFloorMul := fun α => (hCeilSpec α).2.2.1
    hQLe15 := fun α => (hCeilSpec α).2.2.2.1
    hScaledDLeQ2 := fun α => (hCeilSpec α).2.2.2.2.1
    hLogQ6 := fun α => mul_K_eta_le_log_modulus hW (by omega) (hq α)
    hSizeLower7 := fun α => by
      have := (hCeilSpec α).2.2.2.2.2.1
      rw [mul_assoc] at this
      show sc.Y ^ sc.n * (g.β * sc.T ^ 3) ^ cS ≤ _
      exact (le_mul_of_one_le_left (mul_nonneg (by linarith) (pow_nonneg (mul_nonneg (by linarith)
        (by positivity)) _)) hOneLeCardD).trans this
    hSizeMulLe := fun α => (hCeilSpec α).2.2.2.2.2.2.1
    hSizeLe11 := fun α => (hCeilSpec α).2.2.2.2.2.2.2.1
    hLogSumLe4 := hSumLogLe
    hYPowLe2 := fun α => by rw [mul_assoc]; exact (hCeilSpec α).2.2.2.2.2.2.2.2.1
    frameData5 := frameData5
    excluded := excluded
    hTransfer22 := ?_
    firstMap := firstMap
    spec2 := hSpec14 }⟩
  · refine ⟨⟨⟨?_, ?_⟩, wideScaleParameters_cube hW (by omega)⟩, wideScaleParameters_cube hW (by omega), ?_, hDPowLeT.trans (self_le_cube hT)⟩
    · show (sc.T ^ (3 * cS + 3))⁻¹ ≤ ((sc.T ^ 3) ^ cS)⁻¹
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
    · exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ h1 (by omega)).trans hW.2.2.1)
    · show w.HasVanishingLift sc.ω ⌊sc.lo⌋₊ ((sc.T ^ 3) ^ cS)⁻¹
      refine Setup2.HasVanishingLift.mono w ?_ hNondeg
      rw [← pow_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))
  · refine ⟨min_le_left _ _, (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      (min_le_right _ _).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))),
      inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by omega))⟩
  · intro U' Y' hU' hY'
    let qq : σ ⊕ σ → ℕ := Sum.elim floorQuot (fun α => ceilQuot α * h ^ 2)
    let weightFamily : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := Sum.elim (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)
    have hq' : ∀ k, NeZero (qq k) := fun k => Sum.rec (motive := fun k => NeZero (qq k)) hNeZero23 hNeZeroProd k
    let dataFamily : ∀ k, w.RationalApproximantFamily shiftedScale.ω component2 (qq k) shiftedScale.n (weightFamily k) (sc.T ^ ch) (g.β * sc.T ^ ch) (sc.T ^ (3 * cS + 30))⁻¹
        (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹ := fun k =>
      Sum.rec (motive := fun k => w.RationalApproximantFamily shiftedScale.ω component2 (qq k) shiftedScale.n (weightFamily k) (sc.T ^ ch) (g.β * sc.T ^ ch)
        (sc.T ^ (3 * cS + 30))⁻¹ (sc.T ^ (4 * (3 * cS + 30) + 4))⁻¹ (sc.T ^ (3 * cS + 30))⁻¹) hQuotData hFactorData k
    let approxFamily : ∀ k, SampleDomain → ResidueVector w.D (qq k) := fun k => Sum.rec (motive := fun k => SampleDomain → ResidueVector w.D (qq k)) U' Y' k
    have hNondegFamily : ∀ k, Uniform2 (approxFamily k) := fun k => Sum.rec (motive := fun k => Uniform2 (approxFamily k)) hU' hY' k
    let cc : σ ⊕ σ → ℝ≥0 := Sum.elim (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
      (fun α => (s α / (g.β * sc.T ^ 3)).toNNReal)
    have hBetaT3Pos : 0 < g.β * sc.T ^ 3 := by positivity
    have hcc : ∀ k, cc k ≤ 1 := by
      intro k
      have : ∀ α, (s α / (g.β * sc.T ^ 3)).toNNReal ≤ 1 := fun α => by
        rw [Real.toNNReal_le_one]; exact (div_le_one hBetaT3Pos).2 (hSLeBetaT3 α)
      cases k <;> exact this _
    have hN : Fintype.card (σ ⊕ σ) ≤ 2 * Fintype.card σ + 1 := by rw [Fintype.card_sum]; omega
    have hSumBound := error_terms_le_lambda (ch := ch) (cS := cS) (N := 2 * Fintype.card σ + 1) hT hβ hWideParams.2.2.2.2.1 (by omega)
      (by push_cast; linarith) hCardDNonneg hCardLeT hDNonneg hDLeT
    have key := Setup2.isGoodCombinedPoint_singleConjugate w shiftedScale (β := component2) dataFamily
      (fun k => Sum.rec (motive := fun k => IsDecreasingProfile sc.n (weightFamily k)) (fun α => (hst α 0).1) (fun α => (hst α 1).1) k)
      approxFamily hNondegFamily cc hcc hN (by omega) (one_le_pow₀ (by linarith)) (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ (one_le_pow₀ h1)) (by positivity)
      (δ := (sc.T ^ (3 * cS + 3))⁻¹ / 2) (by positivity) hOmegaValid hSumBound.1 le_rfl hSumBound.2.1 hSumBound.2.2.1 hSumBound.2.2.2.1 hSumBound.2.2.2.2
    have e1 : (fun k : σ ⊕ σ => k.elim (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * shiftedScale.T) 0)
        (fun α => scaledTowerProfile g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * shiftedScale.T) 1)) =
        (fun k m μ => cc k * weightFamily k m μ) := by
      funext k m μ
      cases k with
      | inl α => exact (smul_scaledTowerProfile g _ _ _ (hs0 α) hBetaT3Pos 0 m μ).symm
      | inr α => exact (smul_scaledTowerProfile g _ _ _ (hs0 α) hBetaT3Pos 1 m μ).symm
    have e2 : (fun k : σ ⊕ σ => k.elim (fun α => w.galoisIntegerLift 1 (U' α)) (fun α => w.galoisIntegerLift 1 (Y' α))) =
        (fun k => w.galoisIntegerLift 1 (approxFamily k)) := by
      funext k; cases k <;> rfl
    have hFamilyEq : (fun k : σ ⊕ σ => k.elim (fun α => (s α / (g.β * shiftedScale.T)).toNNReal • (frameData5 α).Y (U' α))
        (fun α => (s α / (g.β * shiftedScale.T)).toNNReal • (excluded α).Y (Y' α))) = (fun k => cc k • (dataFamily k).Y (approxFamily k)) := by
      funext k
      cases k with
      | inl α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (frameData5 α).Y (U' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (hQuotData α).Y (U' α)
        rw [hDef4]
      | inr α =>
        show (s α / (g.β * sc.T ^ 3)).toNNReal • (excluded α).Y (Y' α) = (s α / (g.β * sc.T ^ 3)).toNNReal • (hFactorData α).Y (Y' α)
        rw [hEqn2]
    rw [e1, e2, hFamilyEq]
    exact key

end ZeroEstimates.Field.Quantitative2
