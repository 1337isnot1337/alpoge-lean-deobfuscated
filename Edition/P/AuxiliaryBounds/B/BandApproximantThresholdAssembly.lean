/- Reading edition
Assuming band approximants exist, produces for any constants a threshold c0 such that
every larger c yields the required approximation conclusion for all admissible
configurations, combining earlier uniform estimates.
-/

module
public import P.AuxiliaryBounds.P.PrimeStageContextStructure
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.P.PrimeCountingCardinalityBounds
public import P.AuxiliaryBounds.G.GradedFamilySumSplitting
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.AuxiliaryBounds.N.NondegeneratePairToolkit

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.BandApproximantAssembly
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_threshold_of_band_approximant (hH : BandApproximantExists L) : ∀ c₂ cF : ℕ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero;
      (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 ∧ norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 ≤ sc.T ^ 6 := by
  intro c₂ cF
  refine ⟨0, ?_⟩
  intro c _ w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.modulusNeZero
  have hHundredLeScale : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hScalePowTenLeT : w.supportedSet ^ 10 ≤ sc.T := hyp.hGood14.2.2.2
  have hScaleNonneg : (0 : ℝ) ≤ w.supportedSet := by linarith
  have hCardDLeScale : (Fintype.card w.D : ℝ) ≤ w.supportedSet := Setup2.card_index_le_scale (w := w)
  have hFinrankEqCardD : (Module.finrank ℚ L : ℝ) = Fintype.card w.D := by
    exact_mod_cast (Setup2.card_index_eq_finrank2 (w := w)).symm
  have hTenPowTwentyLeT : (10 : ℝ) ^ 20 ≤ sc.T := by
    have h1 : (100 : ℝ) ^ 10 ≤ w.supportedSet ^ 10 := pow_le_pow_left₀ (by norm_num) hHundredLeScale 10
    have h2 : (10 : ℝ) ^ 20 = 100 ^ 10 := by norm_num
    linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTenPowTwentyLeT
  have hScaleLeTenthRoot : w.supportedSet ≤ sc.T ^ ((1 : ℝ) / 10) := by
    have h := Real.rpow_le_rpow (pow_nonneg hScaleNonneg 10) hScalePowTenLeT (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hScaleNonneg,
      show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num, Real.rpow_one] at h
  have hd : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
    rw [hFinrankEqCardD]; exact hCardDLeScale.trans hScaleLeTenthRoot
  have hcard : (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) ≤ sc.T ^ 4 / 2 :=
    hyp.card_indexType_le_T_pow_four hTenPowTwentyLeT hd sc.n_le_T2
  refine ⟨hcard.trans (by nlinarith [pow_nonneg (zero_le_one.trans hOneLeT) 4]), ?_⟩
  have hX : Uniform2 (fun t γ => U.lv.copyPoints γ t) :=
    Uniform2.of_pair_left (E := fun o γ => U.lv.copyPoints γ o) (E' := fun o α => V α o) U.lv.nondegenerate
  have hPointMapNondeg : ∀ γ, Uniform2 (U.lv.copyPoints γ) := ((nondegenerate_family_iff (E := fun γ o => U.lv.copyPoints γ o)).1 hX).1
  have hn₂ : U.sc₂.n = sc.n := U.inner.1.2.1
  have hInnerYEq : U.sc₂.Y = sc.Y := U.inner.1.2.2.2.1
  have hNMulLogYNonneg : (0 : ℝ) ≤ sc.n * Real.log sc.Y :=
    mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans sc.one_le_log_Y)
  have hTwiceCardDSqLeT : 2 * (Fintype.card w.D : ℝ) ^ 2 ≤ sc.T := by
    have hTwoLeScalePowEight : (2 : ℝ) ≤ w.supportedSet ^ 8 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeScale 8)
    have hsq : (Fintype.card w.D : ℝ) ^ 2 ≤ w.supportedSet ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hCardDLeScale 2
    have hScalePowTenEq : w.supportedSet ^ 10 = w.supportedSet ^ 2 * w.supportedSet ^ 8 := by ring
    nlinarith [pow_nonneg hScaleNonneg 2]
  have hPartNormSqLe : ∀ γ, norm2 (U.lv.Λ.part γ (U.lv.copyPoints γ)) ^ 2 ≤ 2 * sc.T ^ 2 := by
    intro γ
    have h := U.lv.Λ.norm_sq_eq_weighted_step_sum γ (U.lv.copyPoints γ) (hPointMapNondeg γ)
    rw [hn₂, hInnerYEq] at h
    have h2 : 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y ≤ sc.T * sc.T := by
      have := mul_le_mul hTwiceCardDSqLeT sc.depthBound2 hNMulLogYNonneg (zero_le_one.trans hOneLeT)
      linarith
    nlinarith
  have hsplit := (OrderedLevels.StructuralData.pointToModel_split_norm_sq U.lv.Λ U.lv.copyPoints hX).2.2.2
  rw [hsplit]
  calc ∑ γ, norm2 (U.lv.Λ.part γ (U.lv.copyPoints γ)) ^ 2 ≤ ∑ term2 : CopyIndex2 κ Ps sc.n, 2 * sc.T ^ 2 :=
        Finset.sum_le_sum fun γ _ => hPartNormSqLe γ
    _ = (Fintype.card (CopyIndex2 κ Ps sc.n) : ℝ) * (2 * sc.T ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ sc.T ^ 4 / 2 * (2 * sc.T ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = sc.T ^ 6 := by ring

end ZeroEstimates.Field.Quantitative2.LowerBound.BandApproximantAssembly
