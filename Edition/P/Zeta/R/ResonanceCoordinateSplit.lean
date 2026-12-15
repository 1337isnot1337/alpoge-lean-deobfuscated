/- Reading edition
Defines a capped indicator weight and complementary coordinate tables, proves boundedness
and measurability, and shows the two tables are admissible profiles summing to the scaled
linear table with controlled consecutive differences.
-/

module

public import P.Zeta.W.WeightTableLayerDefinitions
public import P.Zeta.B.BoxClosureFixedPolarFacts

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def indicatorCappedWeight (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : ℝ≥0 := U.indicator (fun μ => (min (a : ℝ) (e' * μ)).toNNReal) μ

def cappedMonomialTable (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * indicatorCappedWeight a U e' μ * b j μ

def complementCoord (r : ℕ) (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (b c : ℕ → ℝ → ℝ≥0) : ProfileFamily r := fun i j μ =>
  ((r - (i : ℕ) : ℕ) : ℝ≥0) * (a - indicatorCappedWeight a U e' μ) * b j μ + a * c j μ

end ZetaTheory.LayerDecomposition

namespace ZetaTheory.LayerDecomposition.ResonanceSplit

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem cappedIndicator_le (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : indicatorCappedWeight a U e' μ ≤ a := by
  classical
  unfold indicatorCappedWeight
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_iff_le_coe.2 (min_le_left _ _)
  · simp [Set.indicator_apply, hμ]

theorem cappedIndicator_le_linear (a : ℝ≥0) (U : Set ℝ) (e' : ℕ) (μ : ℝ) : indicatorCappedWeight a U e' μ ≤ ((e' : ℝ) * μ).toNNReal := by
  classical
  unfold indicatorCappedWeight
  by_cases hμ : μ ∈ U
  · simp only [Set.indicator_apply, if_pos hμ]
    exact Real.toNNReal_le_toNNReal (min_le_right _ _)
  · simp [Set.indicator_apply, hμ]

theorem measurable_cappedIndicator (a : ℝ≥0) {U : Set ℝ} (hU : MeasurableSet U) (e' : ℕ) : Measurable (indicatorCappedWeight a U e') := by
  unfold indicatorCappedWeight
  exact (Measurable.real_toNNReal (measurable_const.min (measurable_const.mul measurable_id))).indicator hU

theorem liftCoord_isProfile (L : LayerData p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    IsDecreasingTable n (cappedMonomialTable r L.a U e' L.b) := by
  intro i
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact (measurable_const.mul (measurable_cappedIndicator L.a hU e')).mul (L.bBounded.1 j)
  · simp only [cappedMonomialTable]
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * indicatorCappedWeight L.a U e' μ * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) (cappedIndicator_le _ _ _ _)) (L.bLeOne j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [cappedMonomialTable]
    exact mul_le_mul' le_rfl (L.bBounded.2.2.1 j μ)
  · funext μ
    simp [cappedMonomialTable, L.bBounded.2.2.2 j (L.rankLeN.trans hj)]

theorem complementCoord_isProfile (L : LayerData p n) {U : Set ℝ} (hU : MeasurableSet U) (r e' : ℕ) :
    IsDecreasingTable n (complementCoord r L.a U e' L.b L.c) := by
  intro i
  obtain ⟨boundCoeff, hBc⟩ := L.cBounded.2.1
  refine ⟨fun j => ?_, ⟨(r : ℝ≥0) * L.a + L.a * boundCoeff, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · exact ((measurable_const.mul (measurable_const.sub (measurable_cappedIndicator L.a hU e'))).mul
      (L.bBounded.1 j)).add (measurable_const.mul (L.cBounded.1 j))
  · simp only [complementCoord]
    refine add_le_add ?_ (mul_le_mul' le_rfl (hBc j μ))
    calc ((r - (i : ℕ) : ℕ) : ℝ≥0) * (L.a - indicatorCappedWeight L.a U e' μ) * L.b j μ ≤ (r : ℝ≥0) * L.a * 1 :=
          mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le r i)) tsub_le_self) (L.bLeOne j μ)
      _ = (r : ℝ≥0) * L.a := mul_one _
  · simp only [complementCoord]
    exact add_le_add (mul_le_mul' le_rfl (L.bBounded.2.2.1 j μ)) (mul_le_mul' le_rfl (L.cBounded.2.2.1 j μ))
  · funext μ
    simp [complementCoord, L.bBounded.2.2.2 j (L.rankLeN.trans hj), L.cBounded.2.2.2 j (L.rankLeN.trans hj)]

theorem rho_succ_eq_cast_succ_sub_one2 (r : ℕ) (i : Fin r) : ZetaTheory.ProjectiveLineShells.rho2 r i.succ = ZetaTheory.ProjectiveLineShells.rho2 r i.castSucc - 1 := by
  simp only [ZetaTheory.ProjectiveLineShells.rho2, Fin.val_succ, Fin.coe_castSucc]
  push_cast
  ring

end ZetaTheory.LayerDecomposition.ResonanceSplit

namespace ZetaTheory.LayerDecomposition

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem resonance_split_properties (L : LayerData p n) {B : Set ℝ} (hB : isIndicatorOn L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (e' : ℕ) :
    IsDecreasingTable n (cappedMonomialTable r L.a (nearMultipleSet L.a B e) e' L.b) ∧ IsDecreasingTable n (complementCoord r L.a (nearMultipleSet L.a B e) e' L.b L.c) ∧
      isModuliDominated p (cappedMonomialTable r L.a (nearMultipleSet L.a B e) e' L.b) ∧ isModuliDominated p (complementCoord r L.a (nearMultipleSet L.a B e) e' L.b L.c) ∧
      (cappedMonomialTable r L.a (nearMultipleSet L.a B e) e' L.b + complementCoord r L.a (nearMultipleSet L.a B e) e' L.b L.c = L.a • linearStageWeights r L.b L.c) ∧
      (e' = 0 → cappedMonomialTable r L.a (nearMultipleSet L.a B e) e' L.b = 0) ∧
      (∀ (i : Fin r) (j : ℕ), ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow p,
        cappedMonomialTable r L.a (nearMultipleSet L.a B e) e' L.b i.castSucc j μ ≤
          cappedMonomialTable r L.a (nearMultipleSet L.a B e) e' L.b i.succ j μ + ((e' : ℝ) * μ).toNNReal) ∧
      isInterlaced p (oddResonanceTable r L.a L.c L.weightDepth B e) := by
  classical
  have hU : MeasurableSet (nearMultipleSet L.a B e) := BoxClosurePolarity.measurableSet_resonanceBand _ hB.1 e
  refine ⟨ResonanceSplit.liftCoord_isProfile L hU r e', ResonanceSplit.complementCoord_isProfile L hU r e', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j μ _
    simp only [cappedMonomialTable]
    refine mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl
    simp [Fin.val_succ]
  · intro i j μ _
    simp only [complementCoord]
    refine add_le_add (mul_le_mul' (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left ?_ r)) le_rfl) le_rfl) le_rfl
    simp [Fin.val_succ]
  · funext i j μ
    have h := add_tsub_cancel_of_le (ResonanceSplit.cappedIndicator_le L.a (nearMultipleSet L.a B e) e' μ)
    simp only [cappedMonomialTable, complementCoord, linearStageWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc _ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * (indicatorCappedWeight L.a (nearMultipleSet L.a B e) e' μ + (L.a - indicatorCappedWeight L.a (nearMultipleSet L.a B e) e' μ)) *
          L.b j μ + L.a * L.c j μ := by ring
      _ = _ := by rw [h]; ring
  · rintro rfl
    funext i j μ
    simp [cappedMonomialTable, indicatorCappedWeight, Set.indicator_apply, min_eq_right L.a.coe_nonneg]
  · intro i j μ _
    simp only [cappedMonomialTable]
    have hi : r - (i.castSucc : ℕ) = r - (i.succ : ℕ) + 1 := by
      have := i.isLt
      simp only [Fin.val_succ, Fin.coe_castSucc]
      omega
    rw [hi, Nat.cast_add, Nat.cast_one, add_mul, add_mul, one_mul, add_le_add_iff_left]
    calc indicatorCappedWeight L.a (nearMultipleSet L.a B e) e' μ * L.b j μ ≤ indicatorCappedWeight L.a (nearMultipleSet L.a B e) e' μ * 1 :=
          mul_le_mul' le_rfl (L.bLeOne j μ)
      _ = indicatorCappedWeight L.a (nearMultipleSet L.a B e) e' μ := mul_one _
      _ ≤ _ := ResonanceSplit.cappedIndicator_le_linear _ _ _ _
  · refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
    · by_cases hμ : μ ∈ nearMultipleSet (L.a : ℝ) B e
      · by_cases hj : j < L.weightDepth
        · simp only [oddResonanceTable, Set.indicator_apply, if_pos hμ, if_pos hj]
          refine Real.toNNReal_le_toNNReal (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)))
          rw [ResonanceSplit.rho_succ_eq_cast_succ_sub_one2]
          linarith
        · simp [oddResonanceTable, Set.indicator_apply, hμ, hj]
      · simp [oddResonanceTable, Set.indicator_apply, hμ]
    · by_cases hμ : μ ∈ nearMultipleSet (L.a : ℝ) B e
      · by_cases hj1 : j + 1 < L.weightDepth
        · have hj : j < L.weightDepth := by omega
          simp only [oddResonanceTable, Set.indicator_apply, if_pos hμ, if_pos hj, if_pos hj1]
          apply Real.toNNReal_le_toNNReal
          have hB' : μ ∈ B := hμ.1.1
          have hhi : μ ∉ highRange (L.a    : ℝ) := hμ.1.2
          have hb1 : L.b j μ = 1 :=      by rw [hB.2 j μ hhi, if_pos ⟨hj, hB'⟩]
          have hLBound := L.bAddNextCLe j μ
          rw [hb1] at hLBound
          have hc : (1 : ℝ) + (L.c (j    + 1) μ : ℝ) ≤ (L.c j μ : ℝ) := by exact_mod_cast hLBound
          have hlt : μ < 0.76 * (L.a     : ℝ) := by
            simp only [highRange, Set.mem_setOf_eq, not_le] at hhi
            exact hhi
          have ha : (0 : ℝ) < L.a :=     L.a_pos
          have hg : multipleTentWeight (L.a : ℝ) e μ ≤ 3 * L.a := by
            refine max_le (by positivity) ?_
            have := abs_nonneg ((L.a     : ℝ) - e * μ)
            linarith
          rw [ResonanceSplit.rho_succ_eq_cast_succ_sub_one2]
          nlinarith
        · simp [oddResonanceTable, Set.indicator_apply, hμ, hj1]
      · simp [oddResonanceTable, Set.indicator_apply, hμ]

end ZetaTheory.LayerDecomposition
