/- Reading edition
Develops foundational lemmas for decreasing-profile increments, window-weight
measurability, cone membership, log-measure integrability, and discrete Abel summation
identities with min(m, m') + 1 kernels underlying layered digit sum calculations.
-/

module
public import P.ZeroEstimates.L.LayeredProfileConeMetricsAndSteps
public import P.CoordinateModels.W.WindowSchemeGeneratorCone
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
public import P.PrimeCoordinates.M.ModularReductionLevelLift
public import P.CoordinateModels.W.WindowStepApproximationOnUnitToPRange
public import P.PrimeCoordinates.T.TransportedFamilyConeIdentities
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

theorem measurableSet_admissibleWindow : MeasurableSet (admissibleWindow p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (isWindowWeight_windowOne (p := p)).1.1

theorem is_window_weight_cut_out {f : ℝ → ℝ≥0} (hf : Measurable f) (hb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) : isWindowWeight p (ZeroEstimates.cut2 p f) := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨⟨hf.indicator measurableSet_admissibleWindow, ⟨B, ?_⟩⟩, fun μ hμ => Set.indicator_of_notMem hμ f⟩
  rintro _ ⟨μ, -, rfl⟩
  exact (Set.indicator_le_self (admissibleWindow p) f μ).trans (hB μ)

abbrev digitWeightContribution (a : ℕ → ℝ → ℝ≥0) (p m : ℕ) : ℝ → ℝ≥0 := ZeroEstimates.cut2 p (a m - a (m + 1))

theorem isWindowWeight_digitDiff (ha : IsDecreasingProfile n a) (m : ℕ) : isWindowWeight p (digitWeightContribution a p m) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact is_window_weight_cut_out ((hm m).sub (hm (m + 1))) ⟨B, fun μ => tsub_le_self.trans (hB m μ)⟩

theorem isWindowWeight_cut (ha : IsDecreasingProfile n a) (m : ℕ) : isWindowWeight p (ZeroEstimates.cut2 p (a m)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  exact is_window_weight_cut_out (hm m) ⟨B, hB m⟩

theorem layeredDigitSum_eq_boxSum : layeredDigitSum S n a E = coneSum (Finset.range n) fun m => S.G (digitWeightContribution a p m) n (m + 1) E := rfl

theorem cone_tangentRealization : IsBoxCone {x | Cone (S.coneGenerators n E) x} :=
  ⟨Cone.zero, fun c _ hx => Cone.smul c hx, fun _ hx _ hy => Cone.box hx hy⟩

theorem cone_layer_term (ha : IsDecreasingProfile n a) {m : ℕ} (hm : m < n) : Cone (S.coneGenerators n E) (S.G (digitWeightContribution a p m) n (m + 1) E) :=
  Cone.gen (Or.inl ⟨_, _, isWindowWeight_digitDiff ha m, hm, rfl⟩)

theorem cone_layeredDigitSum (ha : IsDecreasingProfile n a) : Cone (S.coneGenerators n E) (layeredDigitSum S n a E) := by
  rw [layeredDigitSum_eq_boxSum]
  exact (cone_tangentRealization S).coneSum fun m hm => cone_layer_term S ha (Finset.mem_range.1 hm)

abbrev generatorCone (S : Scheme2 D) (n : ℕ) (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F := {x | Cone (S.coneGenerators n E) x}

theorem digitDiff_add (ha : IsDecreasingProfile n a) (hb : IsDecreasingProfile n b) (m : ℕ) : digitWeightContribution (a + b) p m = digitWeightContribution a p m + digitWeightContribution b p m := by
  funext μ
  simp only [digitWeightContribution, ZeroEstimates.cut2, Pi.add_apply]
  by_cases h : μ ∈ admissibleWindow p
  · simp only [Set.indicator_of_mem h, Pi.sub_apply, Pi.add_apply]
    exact (tsub_add_tsub_comm (ha.2.2.1 m μ) (hb.2.2.1 m μ)).symm
  · simp [Set.indicator_of_notMem h]

theorem digitDiff_smul (t : ℝ≥0) (m : ℕ) : digitWeightContribution (t • a) p m = t • digitWeightContribution a p m := by
  funext μ
  simp only [digitWeightContribution, ZeroEstimates.cut2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases h : μ ∈ admissibleWindow p
  · simp [Set.indicator_of_mem h, mul_tsub]
  · simp [Set.indicator_of_notMem h]

theorem generator_zero_eq_zero (j : ℕ) (hj : j ≤ n) (hE : Uniform2 E) : S.G 0 n j E = 0 := by
  have h := S.generator_smul_weight (isWindowWeight.topPath (p := p)) 0 hj hE
  simpa using h

theorem sum_sub_last_eq_weighted_diff (X : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (X i - X n) = ∑ m ∈ Finset.range n, ((m : ℝ) + 1) * (X m - X (m + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∑ i ∈ Finset.range n, (X i - X (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) + n * (X n - X (n + 1)) := by
      rw [Finset.sum_congr rfl fun i _ => (show X i - X (n + 1) = (X i - X n) + (X n - X (n + 1)) by ring),
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h, ih]
    push_cast
    ring

theorem double_sum_min_eq_product_sum (X Y : ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ Finset.range n, ∑ m' ∈ Finset.range n,
        (((min m m' : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y m' - Y (m' + 1))) =
      ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ∑ m ∈ Finset.range n, (((min m n : ℕ) : ℝ) + 1) * ((X m - X (m + 1)) * (Y n - Y (n + 1))) =
        (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) := by
      rw [sum_sub_last_eq_weighted_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_left (Finset.mem_range.1 hm).le]
      ring
    have h2 : ∑ m' ∈ Finset.range n, (((min n m' : ℕ) : ℝ) + 1) * ((X n - X (n + 1)) * (Y m' - Y (m' + 1))) =
        (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) := by
      rw [sum_sub_last_eq_weighted_diff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [min_eq_right (Finset.mem_range.1 hm).le]
      ring
    have h3 : ∑ i ∈ Finset.range n, (X i - X (n + 1)) * (Y i - Y (n + 1)) =
        ∑ i ∈ Finset.range n, (X i - X n) * (Y i - Y n) + (Y n - Y (n + 1)) * ∑ i ∈ Finset.range n, (X i - X n) +
          (X n - X (n + 1)) * ∑ i ∈ Finset.range n, (Y i - Y n) + n * ((X n - X (n + 1)) * (Y n - Y (n + 1))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      rw [show (n : ℝ) * ((X n - X (n + 1)) * (Y n - Y (n + 1))) =
        ∑ _i ∈ Finset.range n, ((X n - X (n + 1)) * (Y n - Y (n + 1))) by simp]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    conv_lhs => simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ, h3]
    rw [ih, h1, h2, min_self]
    push_cast
    ring

theorem isDecreasingProfile_smul2 {γ γ' : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (h' : isAdmissibleWeight p γ') :
    Integrable (fun μ => (γ μ : ℝ) * γ' μ) (logMeasure p) := by
  have := isAdmissibleWeight.integrable2 (m := logMeasure p) ProjectionDecomposition.log_measure_compl_Ico_eq_zero (h.mul h')
  simpa using this

theorem integrable_admissibleWeight {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) : Integrable (fun μ => (γ μ : ℝ)) (logMeasure p) :=
  isAdmissibleWeight.integrable2 (m := logMeasure p) ProjectionDecomposition.log_measure_compl_Ico_eq_zero h

theorem coe_digitDiff_eq_sub (ha : IsDecreasingProfile n a) (m : ℕ) (μ : ℝ) :
    (digitWeightContribution a p m μ : ℝ) = (ZeroEstimates.cut2 p (a m) μ : ℝ) - ZeroEstimates.cut2 p (a (m + 1)) μ := by
  simp only [digitWeightContribution, ZeroEstimates.cut2]
  by_cases h : μ ∈ admissibleWindow p
  · simp [Set.indicator_of_mem h, NNReal.coe_sub (ha.2.2.1 m μ)]
  · simp [Set.indicator_of_notMem h]

theorem cut_at_depth_eq_zero (ha : IsDecreasingProfile n a) (μ : ℝ) : ZeroEstimates.cut2 p (a n) μ = 0 := by
  simp [ha.2.2.2 n le_rfl, ZeroEstimates.cut2]

theorem isDecreasingProfile_truncatedRamp {γ : ℝ → ℝ≥0} {j : ℕ} (hGammaMeasurable2 : Measurable γ) (hGammaBounded : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B)
    (hj : j ≤ n) : IsDecreasingProfile n (prefixProfile j γ) := by
  obtain ⟨B, hB⟩ := hGammaBounded
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold prefixProfile; split_ifs
    · exact hGammaMeasurable2
    · exact measurable_const
  · unfold prefixProfile; split_ifs
    · exact hB μ
    · exact bot_le
  · unfold prefixProfile; split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (Nat.lt_of_succ_lt h1) h2
    · exact bot_le
    · exact le_rfl
  · unfold prefixProfile; rw [if_neg (by omega)]

theorem digitDiff_truncated_const (γ : ℝ → ℝ≥0) (k m : ℕ) :
    digitWeightContribution (prefixProfile (k + 1) γ) p m = if m = k then ZeroEstimates.cut2 p γ else 0 := by
  funext μ
  simp only [digitWeightContribution, ZeroEstimates.cut2, prefixProfile]
  by_cases hMKLe : m = k
  · subst hMKLe; simp
  · rcases Nat.lt_or_gt_of_ne hMKLe with h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg hMKLe]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg hMKLe]; simp

end ZeroEstimates.Cone
