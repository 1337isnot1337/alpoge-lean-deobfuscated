/- Reading edition
Establishes measurability, nonnegativity and size bounds for the weight-supported
function, measurability of resonance and remainder bands, and boundedness of the high,
odd-resonance and remainder tables.
-/

module
public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.H.HighWeightTableBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.HighLayerGram

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem measurable_weightSupported (a : ℝ) (e : ℕ) : Measurable (multipleTentWeight a e) := by
  unfold multipleTentWeight
  exact Continuous.measurable (by fun_prop)

theorem weightSupported_nonneg (a : ℝ) (e : ℕ) (μ : ℝ) : 0 ≤ multipleTentWeight a e μ := le_max_left _ _

theorem weightSupported_le_of_lt {a μ : ℝ} (ha : 0 ≤ a) (e : ℕ) (hμ : μ < 0.76 * a) : multipleTentWeight a e μ ≤ a := by
  unfold multipleTentWeight
  have := abs_nonneg (a - e * μ)
  exact max_le ha (by linarith)

theorem rho_le_half (i : Fin (r + 1)) : ZetaTheory.ProjectiveLineShells.rho2 r i ≤ r / 2 := by
  unfold ZetaTheory.ProjectiveLineShells.rho2
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  linarith

theorem measurableSet_resonanceBand (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (nearMultipleSet a B e) := by
  unfold nearMultipleSet highRange
  refine (hB.diff ?_).inter ?_
  · exact measurableSet_Ici
  · exact measurableSet_lt (Continuous.measurable (by fun_prop)) (Continuous.measurable (by fun_prop))

theorem measurableSet_remainderRange (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (remainderRange a lo B) := by
  unfold remainderRange
  refine (MeasurableSet.union ?_ (Finset.measurableSet_biUnion _ fun e _ => measurableSet_resonanceBand a hB e)).compl
  unfold highRange
  exact measurableSet_Ici

theorem highTable_bounded_reexport (L : LayerData p n) : IsDecreasingTable n (highWeightTable r L.a L.b L.c) :=
  ZetaTheory.LayerDecomposition.HighWeightBounds.highWeightTable_bounded L

theorem oddResonanceTable_bounded (L : LayerData p n) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    IsDecreasingTable n (oddResonanceTable r L.a L.c L.weightDepth B e) := by
  obtain ⟨hParamNonneg6, ⟨GaloisTransferData, hBc⟩, hca, _⟩ := L.cBounded
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hEstimateAtE := measurableSet_resonanceBand (L.a : ℝ) hB e
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (GaloisTransferData + r / 2) + L.a * r).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ hEstimateAtE
    by_cases hm : m < L.weightDepth
    · simp only [hm, ↓reduceIte]
      have hc := hParamNonneg6 m
      have hg := measurable_weightSupported (L.a : ℝ) e
      fun_prop
    · simp only [hm, ↓reduceIte]
      exact measurable_const
  · simp only [oddResonanceTable, Set.indicator]
    split_ifs with hμ hm
    · apply Real.toNNReal_le_toNNReal
      have hMuLtScaledA : μ < 0.76 * (L.a : ℝ) := by
        have h := hμ.1.2
        simp only [highRange, Set.mem_setOf_eq, not_le] at h
        exact h
      have hc : (L.c m μ : ℝ) ≤ GaloisTransferData := by exact_mod_cast hBc m μ
      have hg0 := weightSupported_nonneg (L.a : ℝ) e μ
      have hg := weightSupported_le_of_lt ha e hMuLtScaledA
      have h1 : multipleTentWeight L.a e μ * ZetaTheory.ProjectiveLineShells.rho2 r i ≤ multipleTentWeight L.a e μ * (r / 2) :=
        mul_le_mul_of_nonneg_left (rho_le_half i) hg0
      have h2 : multipleTentWeight L.a e μ * (r / 2) ≤ L.a * (r / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * GaloisTransferData := mul_le_mul_of_nonneg_left hc ha
      have h4 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      linarith
    · exact zero_le'
    · exact zero_le'
  · simp only [oddResonanceTable, Set.indicator]
    split_ifs with hμ h1 h2
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      linarith
    all_goals first
      | exact zero_le'
      | exact le_refl _
      | exact absurd (by omega : m < L.weightDepth) h2
  · funext μ
    have hD : ¬ m < L.weightDepth := by
      have := L.rankLeN
      omega
    simp [oddResonanceTable, hD]

theorem remainderTable_bounded (L : LayerData p n) {B : Set ℝ} (hB : MeasurableSet B) :
    IsDecreasingTable n (remainderTable r L.a L.lo L.b L.c B) := by
  obtain ⟨bWitness, _, hba, hbz⟩ := L.bBounded
  obtain ⟨hParamNonneg6, ⟨GaloisTransferData, hBc⟩, hca, hcz⟩ := L.cBounded
  have ha : (0 : ℝ) ≤ L.a := NNReal.coe_nonneg _
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hEstimateAtLo := measurableSet_remainderRange (L.a : ℝ) L.lo hB
  intro i
  refine ⟨fun m => ?_, ⟨(3 * (L.a : ℝ) * (GaloisTransferData + r)).toNNReal, fun m μ => ?_⟩,
    fun m μ => ?_, fun m hm => ?_⟩
  · refine Measurable.indicator ?_ hEstimateAtLo
    have hb := bWitness m
    have hc := hParamNonneg6 m
    fun_prop
  · simp only [remainderTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c m μ : ℝ) ≤ GaloisTransferData := by exact_mod_cast hBc m μ
      have hb1 : (L.b m μ : ℝ) ≤ 1 := by exact_mod_cast L.bLeOne m μ
      have h3 : (L.a : ℝ) * L.c m μ ≤ L.a * GaloisTransferData := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b m μ ≤ L.a * r * 1 := mul_le_mul_of_nonneg_left hb1 (mul_nonneg ha hr)
      have h5 : (0 : ℝ) ≤ L.a * r := mul_nonneg ha hr
      nlinarith
    · exact zero_le'
  · simp only [remainderTable, Set.indicator]
    split_ifs
    · apply Real.toNNReal_le_toNNReal
      have hc : (L.c (m + 1) μ : ℝ) ≤ L.c m μ := by exact_mod_cast hca m μ
      have hb : (L.b (m + 1) μ : ℝ) ≤ L.b m μ := by exact_mod_cast hba m μ
      have h3 : (L.a : ℝ) * L.c (m + 1) μ ≤ L.a * L.c m μ := mul_le_mul_of_nonneg_left hc ha
      have h4 : (L.a : ℝ) * r * L.b (m + 1) μ ≤ L.a * r * L.b m μ :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg ha hr)
      nlinarith
    · exact le_refl _
  · funext μ
    have hBMZero : L.b m = 0 := hbz m (L.rankLeN.trans hm)
    have hc0 : L.c m = 0 := hcz m (L.rankLeN.trans hm)
    simp [remainderTable, hBMZero, hc0]

end ZetaTheory.LayerDecomposition.HighLayerGram
