/- Reading edition
Under the stated window and approximation hypotheses, produces general position data for
every finite stabilizer subgroup attached to the given coordinate pair and index set.
-/

module
public import P.AuxiliaryBounds.G.GeneralPositionOrbitData
public import P.AuxiliaryBounds.D.DigitLiftProfileAssembly

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W}

theorem nonempty_general_position_data (system : Scheme2 D) (hw : StandardWindowConventions) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ProfileHypotheses t lam e S k i₀ n om) {I₀ : Finset CoordSlot} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} (hU : Uniform2 (pair2 firstCoord secondCoord))
    {V : Fin 2 → SampleDomain → ℤ} (hV : ∀ i, DependsOn (V i) (I₀ : Set CoordSlot)) {τ₀ : ℝ} (hBounds31 : Bounds5 τ₀ ![firstCoord, secondCoord] V)
    {N' : Finset (ZMod p)} {Λ Θ J : Type} [Fintype Θ] [Fintype J] {ν : Θ → Λ} {a a' : J → Λ} {sl : Λ → ℤ}
    {Lv : Λ → SampleDomain → ℤ} {η δ ζ ρ : ℝ} (hL : canTransfer W n firstCoord secondCoord I₀ N' η ζ ρ S ν a a' sl Lv) (hcard : N'.card = k)
    (hS : 1 ≤ S) (hn : (n : ℝ) ≤ S) (hnp : n * Real.log p ≤ S) (hNormLe21 : norm2 (partitionValue W (restrictTo I₀)) + 1 ≤ S)
    (ht : 1 ≤ t) (hζ : ζ ≤ 1) (hParameterBound8 : 0 ≤ ζ) (hLiftCondition : 3 ≤ k) (hKtLeP : k * t ≤ p) (hτ : τ₀ ≤ 1 / 8)
    (hErrorTermNonneg3 : 8 * (S + n + 2) * Real.sqrt (Real.binEntropy (4 * τ₀) + 4 * τ₀ * (n * Real.log p)) ≤ δ ^ 2 / 4)
    (hη : 0 ≤ η) (hErrorLeDeltaSq : δ ^ 2 / 4 + 2 * η + LocalEstimates10.inverseSumScale S k ≤ δ ^ 2) (hδ1 : δ ^ 2 ≤ 1) (hDeltaNonneg : 0 < δ) :
    ∀ᶠ I in atTop, ∀ [Fintype (Lift.finiteStabilizer (restrictTo I₀) I)],
      Nonempty (GeneralPositionData system n firstCoord secondCoord t lam e S k i₀ om I₀ (Lift.finiteStabilizer (restrictTo I₀) I) N' ν a a' sl Lv
        (LocalEstimates10.inverseSumScale S k) (1 / k) δ S η (δ ^ 2 / 4) ζ ρ) := by
  have hKPos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hShiftNonneg : (0 : ℝ) ≤ S + n + 2 := by positivity
  have hApplied := pairConesNearFixed_of_approx system hV hBounds31 hτ hShiftNonneg
  have hHN : PairConesNearFixed system n I₀ ![firstCoord, secondCoord] (δ ^ 2 / 4) (S + n + 2) := by
    intro a c ha hc ha' hc' v
    exact (hApplied a c ha hc ha' hc' v).mono hErrorTermNonneg3
  have hCardEq : (ZeroEstimates.Field.Quantitative2.GeneralPosition2.liftResidueSet N').card = k := by
    classical
    unfold ZeroEstimates.Field.Quantitative2.GeneralPosition2.liftResidueSet
    rw [Finset.card_image_of_injective _ OnePoint.coe_injective]
    exact hcard
  have hInvKPos : (0 : ℝ) < 1 / k := by positivity
  obtain ⟨T⟩ := exists_finite_direction_witness (system := system) hw h hU (N' := ZeroEstimates.Field.Quantitative2.GeneralPosition2.liftResidueSet N') (by omega) hInvKPos hS hn hnp
    le_rfl ht
  have eT : 10 * S ^ 2 * (((ZeroEstimates.Field.Quantitative2.GeneralPosition2.liftResidueSet N').card : ℝ)⁻¹ + 1 / k) = LocalEstimates10.inverseSumScale S k := by
    rw [hCardEq]
    simp [LocalEstimates10.inverseSumScale, one_div]
  rw [eT] at T
  have hInvKLe : 1 / (k : ℝ) ≤ LocalEstimates10.inverseSumScale S k := by
    have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS
    have hki : 0 ≤ (k : ℝ)⁻¹ := inv_nonneg.2 hKPos.le
    simp only [LocalEstimates10.inverseSumScale, one_div]
    nlinarith
  have hEventuallyClose : ∀ᶠ I in atTop, ∀ s : ZMod p,
      dist (Lift.subgroupProj (Lift.finiteStabilizer (restrictTo I₀) I)
        (stabilizerProj (restrictTo I₀) (pairedCone system n (shiftedHalfA t lam e om n) (shiftedHalfB t lam e om n) firstCoord secondCoord
          (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W I₀))
        (stabilizerProj (restrictTo I₀) (stabilizerProj (restrictTo I₀) (pairedCone system n (shiftedHalfA t lam e om n)
          (shiftedHalfB t lam e om n) firstCoord secondCoord (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • indexElement W I₀)) ≤
        δ ^ 2 / 4 :=
    Filter.eventually_all.2 fun s => Lift.eventually_dist_stabilizerProj_le (Locality.loc_restrict _) _ (by positivity)
  filter_upwards [hEventuallyClose] with I hI
  intro _
  refine ⟨?_⟩
  exact
    { hw := hw
      hyps := h
      exists_uniform_multiplier_of_lifts := hU
      T := T
      hDeltaNonneg10 := hInvKLe
      hM := hS
      hn := hn
      hnp := hnp
      hSM := le_rfl
      hNormBound23 := hNormLe21
      ht := ht
      hH := hHN
      lifts := hL
      hcard := hcard
      hζ := hζ
      hLiftCondition := hLiftCondition
      hKtLeP := hKtLeP
      hG := fun g hg => hg.1
      hpr := hI
      hη := hη
      hErrorTermNonneg3 := by positivity
      hErrorLeDeltaSq := hErrorLeDeltaSq
      hδ1 := hδ1
      hDeltaNonneg := hDeltaNonneg.le
      hKLower10 := hInvKPos.le
      hParameterBound8 := hParameterBound8 }

end ZeroEstimates.Field.Quantitative2.GeneralPosition2
