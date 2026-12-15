/- Reading edition
Derives basic numeric consequences of field regime parameters and combines per-tile bounds
over a product indexing to obtain joint bounds for clipped window profiles and tiling
tower profiles.
-/

module
public import P.AuxiliaryBounds.T.TilingTowerProfileRegularity
public import P.AuxiliaryBounds.R.RegimeParameterConsequencesPart2
public import P.AuxiliaryBounds.T.TilingProfilesAndDepthRatios
public import P.AuxiliaryBounds.C.CappedTowerProfileEnergyBound
public import P.AuxiliaryBounds.W.WeightedThresholdSumProperties
public import P.AuxiliaryBounds.R.RegularParameterRegime
public import P.AuxiliaryBounds.C.ComponentwiseBoundAssemblyOverField
public import P.AuxiliaryBounds.Q.QuantitativeHypothesisMonotonicity
public import P.AuxiliaryBounds.C.ColumnSliceAbelianProductBound
public import P.AuxiliaryBounds.W.WeightedThresholdHasProperty
public import P.AuxiliaryBounds.F.FieldTowerProfileApproximation
public import P.AuxiliaryBounds.S.SingleLayerTentProfileTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace ParameterBounds4
open ZeroEstimates.RectangleRepresentation

section ParamFacts
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {κ : ℕ} {ω : PrimeWeights2} {g : ExtendedGridPoint} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA tA : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {β : L ≃ₐ[ℚ] L}

theorem regime_basic_bounds (hParams9 : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S :=
  ZeroEstimates.ParameterBounds4.regime_basic_bounds hParams9.1

theorem regime_weight_le_G (hParams9 : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G :=
  ZeroEstimates.ParameterBounds4.regime_weight_le_G hParams9.1

theorem hasUniformProfileBounds_of_regime (hParams9 : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, IsDecreasingProfile (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    HasUniformProfileBounds ω S (2 * m) a :=
  ZeroEstimates.ParameterBounds4.hasUniformProfileBounds_of_regime hParams9.1 hc hst hle

theorem has_of_tiled_window_profiles (hParams9 : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd)
    (hT : TilingParams g Lp m (2 ^ h) k wd r iA tA) (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (clippedAffineRamp (2 ^ h) (indexEquiv2 x).2 (weightedThresholdSum m k wd (r (indexEquiv2 x).1) μ i / profileHeightBound (blockParam m))).toNNReal) β
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hVarPos, hSizeAux17⟩ := regime_basic_bounds hParams9
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hVarPos
  have hScaledEllNonneg : 0 ≤ 200 * ℓ := by linarith [hParams9.1.hBaseBound9]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hSizeFacts := regime_weight_le_G hParams9
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ hSizeFacts
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have hConstSumEq : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSumConst : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [hConstSumEq]; refine le_trans (le_of_eq ?_) hSizeFacts; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hIndexPrimeSpec : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m)) ≤ 1 := by
      unfold clippedAffineRamp; exact min_le_left _ _
    simpa using this
  have hTwoPowSqLeS : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact hSizeAux17
  have hBetaAux := Setup2.Has2.abelianProd (w := w) hParams9.growth_scale (n := 2 * m) (A := 2 ^ h) hTwoPowSqLeS (β := β)
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (clippedAffineRamp (2 ^ h) a (weightedThresholdSum m k wd (r α) μ i / profileHeightBound (blockParam m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => ZeroEstimates.ParameterBounds4.decreasing_clip_weighted_profile hT α a) hIndexPrimeSpec
    (hParams9.size_params_and_prime_power_bound hq hParams9.card_mul_m_mul_sq_le _).1 H
  have hst : HasUniformProfileBounds ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (clippedAffineRamp (2 ^ h) x.1 (weightedThresholdSum m k wd (r x.2) μ i / profileHeightBound (blockParam m))).toNNReal) := by
    refine hasUniformProfileBounds_of_regime hParams9 ?_ (fun _ _ x => ZeroEstimates.ParameterBounds4.decreasing_clip_weighted_profile hT x.2 x.1)
      (fun P x => hIndexPrimeSpec x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have hEquivAux := HypothesisTransport.has_of_equiv (w := w) ((Equiv.prodComm _ _).trans indexEquiv2.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (clippedAffineRamp (2 ^ h) (indexEquiv2 x).2 (weightedThresholdSum m k wd (r (indexEquiv2 x).1) μ i / profileHeightBound (blockParam m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) hBetaAux
  refine HypothesisTransport.has_mono2 hEquivAux ?_ ?_
  · rw [hConstSumEq]
  · rw [hSumConst]

theorem has_of_tiling_tower_profiles (hParams9 : w.FieldRegimeParams κ ω g Lp m h k Y ℓ S G wd)
    (hT : TilingParams g Lp m (2 ^ h) k wd r iA tA) (indexEquiv2 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : IsAdmissibleModulus κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile Lp) β (fun _ => q) (m * wd)
        ((m : ℝ) ^ 38)⁻¹) :
    w.Has2 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile Lp) β (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, hVarPos, hSizeAux17⟩ := regime_basic_bounds hParams9
  have hWdPos : 0 ≤ wd := le_trans (by positivity) hVarPos
  have hOneLeScaledEllPow : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [hParams9.1.hBaseBound9])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hSizeFacts := regime_weight_le_G hParams9
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr indexEquiv2, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hSumConst : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ hSizeFacts
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ hSizeAux17
  have hsg := Setup2.Has2.of_components2 (w := w) hParams9.growth_scale (n := 2 * m) hσ (β := β)
    (s := fun x (_ : Nat.Primes) => (tilingTower hT (indexEquiv2 x).1 (indexEquiv2 x).2 (indexEquiv2 x).1.isLt).truncatedDifferenceProfile Lp)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => ZeroEstimates.ParameterBounds4.decreasing_tower_profile hT (indexEquiv2 x).1 (indexEquiv2 x).2)
    (fun x _ d μ => by exact_mod_cast ZeroEstimates.ParameterBounds4.truncatedDifferenceProfile_le_one _ Lp d μ)
    (hParams9.size_params_and_prime_power_bound hq hParams9.card_mul_m_mul_sq_le σ).1 H
  refine HypothesisTransport.has_mono2 hsg ?_ ?_
  · rw [hsum]
  · rw [hSumConst]

end ParamFacts

end ParameterBounds4

end ZeroEstimates.Field.Quantitative2
