/- Reading edition
Combines integrated pointwise energy estimates with the three-part gram decomposition to
bound the squared interpolated layer norm by the three table grams, the fibre norm and an
error budget.
-/

module
public import P.Zeta.P.PointwiseLayerEnergyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.LayerDecomposition.PointwiseEnergyBounds

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {r n : ℕ}

theorem integrated_energy_le_three_parts (hW : ZeroEstimates.StandardWindowConventions) (hp : 7 ≤ p) (L : LayerData p n) {N : Finset (OnePoint (ZMod p))}
    (hN : N.card = 3) {B : Set ℝ} (hB : isIndicatorOn L B) :
    ∑ j ∈ Finset.range n, nodeEnergyBound p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) +
        ∑ e ∈ oddMultiples L.a L.lo, tableGram p n (oddResonanceTable r L.a L.c L.weightDepth B e) (oddResonanceTable r L.a L.c L.weightDepth B e) +
          tableGram p n (remainderTable r L.a L.lo L.b L.c B) (remainderTable r L.a L.lo L.b L.c B) + logPrimeErrorBound p r n := by
  haveI : IsFiniteMeasure (logMeasure p) := ZeroEstimates.WeightSum.isFiniteMeasure_logMeasure
  have hLevelSpec := HighLayerGram.highTable_bounded_reexport (r := r) L
  have hLevelSpecAt := fun e => HighLayerGram.oddResonanceTable_bounded (r := r) L hB.1 e
  have hLSpec := HighLayerGram.remainderTable_bounded (r := r) L hB.1
  have hSelfPairingEqSumIntegrals : ∀ t : ProfileFamily r, tableGram p n t t =
      ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (t i j μ : ℝ) ^ 2 ∂logMeasure p := by
    intro t
    simp only [tableGram, ZeroEstimates.Cone.blockMinGram, ZeroEstimates.Cone.WindowEstimates2.window_self_pairing_eq_integral_sq]
    exact Finset.sum_comm
  have hWindowMeasureLeLogP : (logMeasure p).real (admissibleWindow p) ≤ Real.log p :=
    (measureReal_mono (Set.subset_univ _)).trans_eq ZeroEstimates.WeightSum.logMeasure_real_univ
  have hc0 : (0 : ℝ) ≤ (r + 1) * (r : ℝ) ^ 2 := by positivity
  have hComponentBound : ∀ j, nodeEnergyBound p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
      ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p +
        ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p +
          ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p +
            (r + 1) * (r : ℝ) ^ 2 * Real.log p := by
    intro j
    have hSumSqIntegrable : Integrable (fun μ => ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2)
        ((logMeasure p).restrict (admissibleWindow p)) :=
      integrable_finset_sum _ fun i _ => integrable_sq2 hLevelSpec i j
    have iL : Integrable (fun μ => ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2) ((logMeasure p).restrict (admissibleWindow p)) :=
      integrable_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrable_sq2 (hLevelSpecAt e) i j
    have iC : Integrable (fun μ => ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2)
        ((logMeasure p).restrict (admissibleWindow p)) :=
      integrable_finset_sum _ fun i _ => integrable_sq2 hLSpec i j
    have hSumSqAddIntegrable : Integrable (fun μ => ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2)
        ((logMeasure p).restrict (admissibleWindow p)) := hSumSqIntegrable.add iL
    have hSumSqAddIntegrable2 : Integrable (fun μ => ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 +
        ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 +
          ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2) ((logMeasure p).restrict (admissibleWindow p)) :=
      hSumSqAddIntegrable.add iC
    have hmono : nodeEnergyBound p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j ≤
        ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂logMeasure p := by
      unfold nodeEnergyBound
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => Finset.sum_nonneg fun i _ => sq_nonneg _)
        (hSumSqAddIntegrable2.add (integrable_const _)) ?_
      filter_upwards [ae_restrict_mem ZeroEstimates.Cone.measurableSet_admissibleWindow] with μ hμ
      exact sum_sq_rho_weight_le_sum_sq_add_error hW hp L hN hB j hμ
    have hAddMem2 : ∫ μ in admissibleWindow p, (∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 +
          ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 +
            ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 + (r + 1) * (r : ℝ) ^ 2) ∂logMeasure p =
        ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p +
          ∫ μ in admissibleWindow p, ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p +
            ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p +
              (logMeasure p).real (admissibleWindow p) * ((r + 1) * (r : ℝ) ^ 2) := by
      rw [integral_add hSumSqAddIntegrable2 (integrable_const _), integral_add hSumSqAddIntegrable iC, integral_add hSumSqIntegrable iL, setIntegral_const,
        smul_eq_mul]
    have hIntegralSumSqEq : ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p =
        ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (highWeightTable r L.a L.b L.c i j μ : ℝ) ^ 2 ∂logMeasure p :=
      integral_finset_sum _ fun i _ => integrable_sq2 hLevelSpec i j
    have eL : ∫ μ in admissibleWindow p, ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
          (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p =
        ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p :=
      (integral_finset_sum _ fun e _ => integrable_finset_sum _ fun i _ => integrable_sq2 (hLevelSpecAt e) i j).trans
        (Finset.sum_congr rfl fun e _ => integral_finset_sum _ fun i _ => integrable_sq2 (hLevelSpecAt e) i j)
    have hIntegralModifiedSumSqEq : ∫ μ in admissibleWindow p, ∑ i : Fin (r + 1), (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p =
        ∑ i : Fin (r + 1), ∫ μ in admissibleWindow p, (remainderTable r L.a L.lo L.b L.c B i j μ : ℝ) ^ 2 ∂logMeasure p :=
      integral_finset_sum _ fun i _ => integrable_sq2 hLSpec i j
    linarith [mul_le_mul_of_nonneg_right hWindowMeasureLeLogP hc0]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => hComponentBound j
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hswap : ∑ j ∈ Finset.range n, ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ i : Fin (r + 1),
        ∫ μ in admissibleWindow p, (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p =
      ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in admissibleWindow p, (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p :=
    Finset.sum_comm
  have hL : ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, tableGram p n (oddResonanceTable r L.a L.c L.weightDepth B e) (oddResonanceTable r L.a L.c L.weightDepth B e) =
      ∑ e ∈ oddMultiples (L.a : ℝ) L.lo, ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
        ∫ μ in admissibleWindow p, (oddResonanceTable r L.a L.c L.weightDepth B e i j μ : ℝ) ^ 2 ∂logMeasure p :=
    Finset.sum_congr rfl fun e _ => hSelfPairingEqSumIntegrals _
  have hH := hSelfPairingEqSumIntegrals (highWeightTable r L.a L.b L.c)
  have hC := hSelfPairingEqSumIntegrals (remainderTable r L.a L.lo L.b L.c B)
  unfold logPrimeErrorBound
  linarith

end ZetaTheory.LayerDecomposition.PointwiseEnergyBounds

namespace ZetaTheory.LayerDecomposition.HighLayerGram

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

theorem interp_norm_sq_le_layers_fibre (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) (L : LayerData p n)
    {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint)
    (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) {Δ : Type} {Z' : SampleDomain → Δ} {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, Invariant2 Z' (y v)) (hDataZ : Uniform2 Z) (hZZPrime : Indep Z Z') {B : Set ℝ} (hB : isIndicatorOn L B) (s : IntegralProjectivePoint) :
    norm2 (interpolatedLayer S L r N ℓ y Z s) ^ 2 ≤
      tableGram p n (highWeightTable r L.a L.b L.c) (highWeightTable r L.a L.b L.c) +
        ∑ e ∈ oddMultiples L.a L.lo, tableGram p n (oddResonanceTable r L.a L.c L.weightDepth B e) (oddResonanceTable r L.a L.c L.weightDepth B e) +
          tableGram p n (remainderTable r L.a L.lo L.b L.c B) (remainderTable r L.a L.lo L.b L.c B) +
            norm2 (fibreInterp p N y (s.weightLevelSet p)) ^ 2 + logPrimeErrorBound p r n := by
  have hnorm : norm2 (interpolatedLayer S L r N ℓ y Z s) ^ 2 ≤
      ∑ j ∈ Finset.range n, nodeEnergyBound p r N (fun _ => L.a • L.b) (fun _ => L.a • L.c) j +
        norm2 (fibreInterp p N y (s.weightLevelSet p)) ^ 2 := by
    have h := norm_sq_fibreInterp_le_energy S hW hn hDataZ hZZPrime N (fun _ => L.a • L.b) (fun _ => L.a • L.c)
      (fun _ => HighWeightBounds.isDecreasingProfile_smul3 L.bBounded L.rankLeN L.a)
      (fun _ => HighWeightBounds.isDecreasingProfile_smul3 L.cBounded L.rankLeN L.a) ℓ hℓ hy (s.weightLevelSet p)
    rw [interpolatedLayer, PointwiseEnergyBounds.smul_table_eq_table_smul]
    exact h
  have hsum := PointwiseEnergyBounds.integrated_energy_le_three_parts (r := r) hW hp L hN hB
  linarith

end ZetaTheory.LayerDecomposition.HighLayerGram
