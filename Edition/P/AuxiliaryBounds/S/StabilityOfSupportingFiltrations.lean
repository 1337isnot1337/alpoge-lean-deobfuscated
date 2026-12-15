/- Reading edition
Shows that supporting filtrations and paired cone elements depend stably on their data,
bounding distances by pointwise profile perturbations through square-root measure factors
and finite sums.
-/

module
public import P.AuxiliaryBounds.C.ConeFibreInterpolationInequalities
public import P.AuxiliaryBounds.P.ProjectiveFramesAndLayeredDigitSums
public import P.AuxiliaryBounds.C.ConeFamilyGramComparison
public import P.AuxiliaryBounds.B.BlockMinGramLinearity
public import P.AuxiliaryBounds.M.MeasurablePiecewiseProfileRefinement
public import P.AuxiliaryBounds.C.ConePairingLowerBounds
public import P.AuxiliaryBounds.A.AveragedFiltrationEstimates
public import P.AuxiliaryBounds.C.ConeFibreInterpolationTransfer
public import P.AuxiliaryBounds.C.ConeStabilizerFixedness
public import P.AuxiliaryBounds.C.ConstantFibreInterpolation
public import P.AuxiliaryBounds.F.FiltrationScoreInsertion
public import P.AuxiliaryBounds.P.PairedConeSquaredDistance
public import P.AuxiliaryBounds.D.DyadicWindowApproximation

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingLowerBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone
open ZeroEstimates.Cone.Invariance2 ZeroEstimates.Cone.WindowPartition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : SampleDomain → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : SampleDomain → ZMod (p ^ n)}

theorem dist_le_of_supporting_filtrations {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N' : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}
    {h h' η : FrobeniusProjectiveFiltration p M} (H : ProjectiveFiltration.IsSupportingFiltration N' z h) (H' : ProjectiveFiltration.IsSupportingFiltration N' z' h') (hη : η.HasFiniteDegree2)
    (hD : norm2 η ^ 2 ≤ ProjectiveFiltration.filtrationScore N' z' η) :
    dist η h ≤ √(norm2 h' ^ 2 - norm2 η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.twice_score_sub_norm_sq_le hη
  have h1 : dist η h' ≤ √(norm2 h' ^ 2 - norm2 η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.dist_le2 H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem degree_le_of_supporting {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N' : Finset (OnePoint (PrimeFieldClosure p))} {z z' : OnePoint (PrimeFieldClosure p) → M.F}
    {h h' η : FrobeniusProjectiveFiltration p M} (H : ProjectiveFiltration.IsSupportingFiltration N' z h) (H' : ProjectiveFiltration.IsSupportingFiltration N' z' h') (hη : η.HasFiniteDegree2) :
    h.degree4 ≤ η.degree4 + norm2 η * norm2 h' - norm2 h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * norm2 h +
      (∑ v ∈ N', norm2 (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold ProjectiveFiltration.filtrationScore at heq hle
  have hip : pairing2 η h' ≤ norm2 η * norm2 h' := (le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)
  have hc1 : ∀ v ∈ N', ProjectiveFiltration.localPairing v (z v) h ≤
      ProjectiveFiltration.localPairing v (z' v) η + dist (z v) (z' v) * norm2 h + norm2 (z' v) * dist η h := by
    intro v _
    have a1 := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm h v (z v) (z' v)
    have a2 := ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem localPairing_lower_bound3 {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {N' : Finset (OnePoint (PrimeFieldClosure p))} {z' : OnePoint (PrimeFieldClosure p) → M.F}
    {h h' η : FrobeniusProjectiveFiltration p M} (H' : ProjectiveFiltration.IsSupportingFiltration N' z' h') (hη : η.HasFiniteDegree2) (s : OnePoint (PrimeFieldClosure p))
    (x : M.F) {A : ℝ} (hA : norm2 η ^ 2 + A ≤ ProjectiveFiltration.filtrationScore N' z' η + ProjectiveFiltration.localPairing s x η) :
    A - norm2 η * (norm2 h' - norm2 η) - norm2 x * dist η h ≤ ProjectiveFiltration.localPairing s x h := by
  have hle := H'.le η hη
  have hip : pairing2 η h' ≤ norm2 η * norm2 h' := (le_abs_self _).trans (abs_inner_le_norm_mul_norm _ _)
  have a2 := ProjectiveFiltration.local_pairing_sub_le_norm_mul_dist η h s x
  have e : norm2 η * (norm2 h' - norm2 η) = norm2 η * norm2 h' - norm2 η ^ 2 := by ring
  linarith

theorem profile_distance_le_of_pointwise {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : IsDecreasingProfile n a₁) (_h₂ : IsDecreasingProfile n a₂) {δ : ℝ}
    (hDeltaNonneg7 : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ admissibleInterval p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    logDistanceSq2 p n a₁ a₂ ≤ n * δ ^ 2 * (logMeasure p).real Set.univ := by
  have := AuxiliaryTheory.CoordinateModels.ProjectionDecomposition.is_finite_measure_log_measure3 (p := p)
  unfold logDistanceSq2
  have hCutOutWeightBound : ∀ i ∈ Finset.range n,
      weightDistSq p (ZeroEstimates.cut2 p (a₁ i)) (ZeroEstimates.cut2 p (a₂ i)) ≤ δ ^ 2 * (logMeasure p).real Set.univ := by
    intro i _
    unfold weightDistSq
    have hle : ∀ μ, ((ZeroEstimates.cut2 p (a₁ i) μ : ℝ) - ZeroEstimates.cut2 p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ admissibleInterval p
      · simp only [ZeroEstimates.cut2, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [ZeroEstimates.cut2, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((ZeroEstimates.cut2 p (a₁ i) μ : ℝ) - ZeroEstimates.cut2 p (a₂ i) μ) ^ 2 ∂logMeasure p ≤ ∫ _μ, δ ^ 2 ∂logMeasure p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (logMeasure p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (logMeasure p).real Set.univ := Finset.sum_le_sum hCutOutWeightBound
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem sum_dist_pairedCone_le {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, IsDecreasingProfile n (a w))
    (hc : ∀ w, IsDecreasingProfile n (c w)) (ha' : ∀ w, IsDecreasingProfile n (a' w)) (hc' : ∀ w, IsDecreasingProfile n (c' w))
    (hE : Uniform2 (pair2 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hClosed4 : ∀ w m, ∀ μ ∈ admissibleInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (pairedCone S n (a w) (c w) E₁ E₂ w ⊞₂ y) (pairedCone S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (logMeasure p).real Set.univ) * δ) := by
  have hTranslatedDistBound : ∀ w ∈ N, dist (pairedCone S n (a w) (c w) E₁ E₂ w ⊞₂ y) (pairedCone S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (logMeasure p).real Set.univ) * δ := by
    intro w _
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (logMeasure p).real Set.univ) * δ = √(2 * n * (logMeasure p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [dist_sq_shiftedStep_eq S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := profile_distance_le_of_pointwise (ha w) (ha' w) hδ (fun m μ hμ => (hClosed4 w m μ hμ).1)
    have h2 := profile_distance_le_of_pointwise (hc w) (hc' w) hδ (fun m μ hμ => (hClosed4 w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (logMeasure p).real Set.univ) * δ := Finset.sum_le_sum hTranslatedDistBound
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem projectiveProfile_perturbation {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ admissibleInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (hInterlace2 : ∀ w m, ∀ μ ∈ admissibleInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (hClosed4 : ∀ w m, ∀ μ ∈ admissibleInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ admissibleInterval p) :
    |(upperProjectiveProfile N a c m μ : ℝ) - upperProjectiveProfile N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(lowerProjectiveProfile N a c m μ : ℝ) - lowerProjectiveProfile N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with hS4
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with hSumPrimeDef
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [hS4, hSumPrimeDef]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (hClosed4 v m μ hμ).1
          have h2 := (hClosed4 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(positiveWeightExcess N (a - c) m μ : ℝ) - positiveWeightExcess N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (deficit_sub_le_sum (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (hInterlace2 v m μ hμ).1]
          have h1 := (hClosed4 v m μ hμ).1
          have h2 := (hClosed4 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [upperProjectiveProfile, lowerProjectiveProfile, ZeroEstimates.cut2, Set.indicator_of_mem hμ]
  rw [← hS4, ← hSumPrimeDef]
  set g := positiveWeightExcess N (a - c) m μ
  set g' := positiveWeightExcess N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem dist_pairedCone_projective_le (hW : StandardWindowConventions) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, IsDecreasingProfile n (a w)) (hc : ∀ w, IsDecreasingProfile n (c w))
    (hac : ∀ w m, ∀ μ ∈ admissibleInterval p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, IsDecreasingProfile n (a' w)) (hc' : ∀ w, IsDecreasingProfile n (c' w))
    (hInterlace2 : ∀ w m, ∀ μ ∈ admissibleInterval p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : Uniform2 (pair2 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hClosed4 : ∀ w m, ∀ μ ∈ admissibleInterval p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (pairedCone S n (upperProjectiveProfile N a c) (lowerProjectiveProfile N a c) E₁ E₂ s) (pairedCone S n (upperProjectiveProfile N a' c') (lowerProjectiveProfile N a' c') E₁ E₂ s) ≤
      √(2 * n * (logMeasure p).real Set.univ) * (2 * N.card * δ) := by
  have hA := isDecreasingProfile_upperMix (N := N) hW ha hc hac
  have hC := isDecreasingProfile_lowerMix (N := N) hW ha hc hac
  have hA' := isDecreasingProfile_upperMix (N := N) hW ha' hc' hInterlace2
  have hC' := isDecreasingProfile_lowerMix (N := N) hW ha' hc' hInterlace2
  rw [show √(2 * n * (logMeasure p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (logMeasure p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [dist_sq_shiftedStep_eq S hA hC hA' hC' hE s]
  have h1 := profile_distance_le_of_pointwise hA hA' (by positivity) (fun m μ hμ => (projectiveProfile_perturbation hac hInterlace2 hClosed4 m hμ).1)
  have h2 := profile_distance_le_of_pointwise hC hC' (by positivity) (fun m μ hμ => (projectiveProfile_perturbation hac hInterlace2 hClosed4 m hμ).2)
  nlinarith

end ZeroEstimates.PairingLowerBounds
