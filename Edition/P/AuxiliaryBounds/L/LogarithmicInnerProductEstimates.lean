/- Reading edition
Proves boundedness, linearity, scaling and congruence properties of the logarithmic inner
product of cut-out profiles, together with nondegeneracy transfer for paired residue maps.
-/

module
public import P.AuxiliaryBounds.C.CombinedTestFamilyEstimates
public import P.AuxiliaryBounds.L.LayerProfileNormComputations
public import P.AuxiliaryBounds.C.ConeLayeredDigitSums
public import P.PrimeCoordinates.L.LogCircleMeasureUniqueness
public import P.AuxiliaryBounds.P.PairingBoxLowerBoundExistence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.LogInnerProduct
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime]

theorem isDecreasingProfile_smul11 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) : IsDecreasingProfile n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · simp [hz m hm']

theorem isDecreasingProfile_mono {i n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile i a) (h : i ≤ n) : IsDecreasingProfile n a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (h.trans hm)⟩

theorem measureReal_univ_eq_log : (logMeasure p).real Set.univ = Real.log p := by
  have h2 : (Measure.map Real.log (logMeasure p)) Set.univ = (logMeasure p) Set.univ := by
    rw [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ]
  rw [LogCircle.map_logMeasure_log, Measure.restrict_apply_univ, Real.volume_Ico, zero_add, sub_zero] at h2
  rw [measureReal_def, ← h2,
    ENNReal.toReal_ofReal (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

theorem logInner_le_of_bounds {f g : ℝ → ℝ≥0} {F G : ℝ} (hf : ∀ μ, (f μ : ℝ) ≤ F) (hg : ∀ μ, (g μ : ℝ) ≤ G)
    (hF : 0 ≤ F) : weightInner p f g ≤ F * G * Real.log p := by
  have := ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  have h := norm_integral_le_of_norm_le_const (μ := logMeasure p) (f := fun μ => (f μ : ℝ) * g μ) (C := F * G)
    (Filter.Eventually.of_forall fun μ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (hf μ) (hg μ) (by positivity) hF)
  rw [measureReal_univ_eq_log, Real.norm_eq_abs] at h
  unfold weightInner
  exact (le_abs_self _).trans h

theorem sum_logInner_cutOut_le {n : ℕ} {f g : ℕ → ℝ → ℝ≥0} {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
    (hf : ∀ m, ∀ μ ∈ admissibleInterval p, (f m μ : ℝ) ≤ F) (hg : ∀ m, ∀ μ ∈ admissibleInterval p, (g m μ : ℝ) ≤ G) :
    ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (f m)) (ZeroEstimates.cut2 p (g m)) ≤ n * (F * G * Real.log p) := by
  have hc : ∀ (u : ℕ → ℝ → ℝ≥0) (U : ℝ), 0 ≤ U → (∀ m, ∀ μ ∈ admissibleInterval p, (u m μ : ℝ) ≤ U) →
      ∀ m μ, (ZeroEstimates.cut2 p (u m) μ : ℝ) ≤ U := by
    intro u U hU hu m μ
    by_cases hμ : μ ∈ admissibleInterval p
    · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact hu m μ hμ
    · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ, NNReal.coe_zero]; exact hU
  calc _ ≤ ∑ m ∈ Finset.range n, F * G * Real.log p :=
        Finset.sum_le_sum fun m _ => logInner_le_of_bounds (hc f F hF hf m) (hc g G hG hg m) hF
    _ = n * (F * G * Real.log p) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem logInner_cutOut_smul_left (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    weightInner p (ZeroEstimates.cut2 p (c • f)) g = c * weightInner p (ZeroEstimates.cut2 p f) g := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1; funext μ
  by_cases hμ : μ ∈ admissibleInterval p <;> simp [ZeroEstimates.cut2, hμ, mul_assoc]

theorem blockMinGram_add_left (n : ℕ) (c : ℝ≥0) (a b C : ℕ → ℝ → ℝ≥0) :
    blockMinGram p n (c • a + c • b) C = c * blockMinGram p n (fun i μ => a i μ + b i μ) C := by
  unfold blockMinGram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (c • a + c • b) i = c • fun μ => a i μ + b i μ := by funext μ; simp [mul_add]
  rw [this, logInner_cutOut_smul_left]

theorem log_inner_cut_out_add {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hBounded23 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    weightInner p (ZeroEstimates.cut2 p (f + g)) (ZeroEstimates.cut2 p h) =
      weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p h) + weightInner p (ZeroEstimates.cut2 p g) (ZeroEstimates.cut2 p h) := by
  have := ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  obtain ⟨hBoundLeft, hBoundRight⟩ := hBounded23
  have hI : ∀ u : ℝ → ℝ≥0, Measurable u → (∃ B : ℝ≥0, ∀ μ, u μ ≤ B) →
      Integrable (fun μ => (ZeroEstimates.cut2 p u μ : ℝ) * ZeroEstimates.cut2 p h μ) (logMeasure p) := by
    rintro u hu ⟨B, hB⟩
    refine Integrable.of_bound (((hu.indicator measurableSet_admissibleWindow).coe_nnreal_real).mul
      ((hh.indicator measurableSet_admissibleWindow).coe_nnreal_real)).aestronglyMeasurable ((B : ℝ) * hBoundLeft)
      (Filter.Eventually.of_forall fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hB μ)))
      (NNReal.coe_le_coe.2 ((Set.indicator_le_self _ _ μ).trans (hBoundRight μ))) (by positivity) (by positivity)
  unfold weightInner
  rw [← integral_add (hI f hf hfb) (hI g hg hgb)]
  congr 1; funext μ
  by_cases hμ : μ ∈ admissibleInterval p <;> simp [ZeroEstimates.cut2, hμ, add_mul]

theorem logInner_cutOut_congr {f f' g : ℝ → ℝ≥0} (h : ∀ μ ∈ admissibleInterval p, f μ * g μ = f' μ * g μ) :
    weightInner p (ZeroEstimates.cut2 p f) (ZeroEstimates.cut2 p g) = weightInner p (ZeroEstimates.cut2 p f') (ZeroEstimates.cut2 p g) := by
  unfold weightInner; congr 1; funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [ZeroEstimates.cut2, hμ]

theorem logInner_cutOut_sub_identity_eq_integral (hw : StandardWindowConventions) {f g : ℝ → ℝ≥0} (hfg : ∀ μ ∈ admissibleInterval p, g μ ≤ f μ) :
    weightInner p (ZeroEstimates.cut2 p (fun μ => f μ - g μ)) (ZeroEstimates.cut2 p identityProfile) = ∫ μ in admissibleInterval p, ((f μ : ℝ) - g μ) * μ ∂logMeasure p := by
  unfold weightInner
  rw [← integral_indicator measurableSet_admissibleWindow]
  congr 1; funext μ
  by_cases hμ : μ ∈ admissibleInterval p
  · have h1 := (mem_window_bounds hw hμ).1
    simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ, identityProfile, NNReal.coe_sub (hfg μ hμ),
      Real.coe_toNNReal _ (by linarith : (0 : ℝ) ≤ μ)]
  · simp [ZeroEstimates.cut2, hμ]

theorem nondegenerate_of_lift {n : ℕ} {E₁ E₂ L L' : SampleDomain → ZMod (p ^ n)} {v : OnePoint (ZMod p)}
    (hE : Uniform2 (pair2 E₁ E₂)) (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') : Uniform2 (pair2 L L') := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  exact DigitPartitions.nondegenerate_ratio_of_unit_matrix hE ((Matrix.isUnit_iff_isUnit_det g).2 hg)

theorem nondegenerate_of_pair_left {n : ℕ} {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) : Uniform2 L := h.of_pair_left

theorem nondegenerate_of_pair_right {n : ℕ} {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) : Uniform2 L' := h.snd

theorem nondegenerate_of_mem {W : ResidueClosureModel p} {N : Finset (OnePoint (ZMod p))} {z z' : OnePoint (PrimeFieldClosure p) → W.M.F} {ξ : FrobeniusProjectiveFiltration p W.M}
    (h : ∀ v ∈ N, z (embed2 (K := PrimeFieldClosure p) p v) = z' (embed2 (K := PrimeFieldClosure p) p v)) :
    ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) z ξ = ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) z' ξ := by
  unfold ProjectiveFiltration.filtrationScore
  rw [Finset.sum_map, Finset.sum_map, Finset.sum_congr rfl fun v hVIn => by rw [h v hVIn]]

end ZeroEstimates.LogInnerProduct
