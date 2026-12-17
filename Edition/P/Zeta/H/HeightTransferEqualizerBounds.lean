/- Reading edition
Derives Lipschitz and weighted-sum bounds for site offsets, establishes upper and lower
bounds for the height minus weighted local offsets, and iterates a doubling scheme to
bound that quantity at rational points. Plain name `heightMinusLocalOffsets` is that
height minus offsets. It is not a diagonal equalizer map.
-/

module

public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.E.EqualizerDoublingStepConstruction
public import P.Zeta.D.DoublingStepCountLogSquareBound
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization
public import P.ZeroEstimates.R.ReductionDefectsAndApproximation
public import P.ZeroEstimates.A.AdjustedHeightSupportLemmas
public import P.ZeroEstimates.D.DisjointSupportPolarApproximation
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ImportedHeightTransferSite
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace EqualizerHeightBounds

variable {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt}

theorem weight_nonneg2 (p : Place2 L) : 0 ≤ h.logPrimeWeight p :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem double_lower_threshold_nonneg (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) : 0 ≤ doubleLowerThreshold S s :=
  Finset.sum_nonneg fun p _ => mul_nonneg (weight_nonneg2 p) (S p).residue_count_nonneg

theorem off_sub_le_dist_mul_len {p : Place2 L} (T : ImportedHeightTransferSite h c p) (y z : h.W.M.F) : T.off y - T.off z ≤ dist y z * T.len := by
  rw [T.off_eq_off_centered y, T.off_eq_off_centered z]
  have e := T.abs_off_sub_le y.center2 z.center2 (Filtration2.degree_truncation (Discretization.mass_eq_one h.toExt) y)
    (Filtration2.degree_truncation (Discretization.mass_eq_one h.toExt) z)
  have d := Filtration2.dist_truncation_le (Discretization.mass_eq_one h.toExt) y z
  have := (abs_le.1 e).2
  nlinarith [T.residue_count_nonneg]

theorem off_le_normFromZero_mul_len {p : Place2 L} (T : ImportedHeightTransferSite h c p) (y : h.W.M.F) : T.off y ≤ norm2 y * T.len := by
  have := off_sub_le_dist_mul_len T y 0
  rw [T.offset_zero] at this
  simpa [norm2] using this

theorem sum_weight_mul_off_le (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) (y : h.W.M.F) :
    ∑ p ∈ s, h.logPrimeWeight p * (S p).off y ≤ norm2 y * doubleLowerThreshold S s := by
  rw [doubleLowerThreshold, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have := off_le_normFromZero_mul_len (S p) y
  nlinarith [weight_nonneg2 (h := h) p]

theorem neg_mul_threshold_le_equalizer (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) {y : h.W.M.F} (hy : h.isFiniteBasic y) :
    -(norm2 y * doubleLowerThreshold S s) ≤ heightMinusLocalOffsets S s y := by
  have h0 := Discretization.height_nonneg30 h.toExt hy
  have := sum_weight_mul_off_le S s y
  rw [heightMinusLocalOffsets]; linarith

theorem diagonalEqualizer_sub_le_height_sub (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) (y w : h.W.M.F) :
    heightMinusLocalOffsets S s w - heightMinusLocalOffsets S s y ≤ h.integratedScore w - h.integratedScore y + dist y w * doubleLowerThreshold S s := by
  have : ∑ p ∈ s, h.logPrimeWeight p * (S p).off y - ∑ p ∈ s, h.logPrimeWeight p * (S p).off w ≤ dist y w * doubleLowerThreshold S s := by
    rw [← Finset.sum_sub_distrib, doubleLowerThreshold, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    have := off_sub_le_dist_mul_len (S p) y w
    nlinarith [weight_nonneg2 (h := h) p]
  rw [heightMinusLocalOffsets, heightMinusLocalOffsets]; linarith

theorem diagonal_equalizer_le_height_add (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) {y : h.W.M.F} (hy : y.mean2 = 0) :
    heightMinusLocalOffsets S s y ≤ h.integratedScore y + norm2 (fixedProj y) * doubleLowerThreshold S s := by
  have : -(norm2 (fixedProj y) * doubleLowerThreshold S s) ≤ ∑ p ∈ s, h.logPrimeWeight p * (S p).off y := by
    rw [doubleLowerThreshold, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    have := (S p).neg_norm_fixed_proj_mul_count_le_offset y hy
    nlinarith [weight_nonneg2 (h := h) p]
  rw [heightMinusLocalOffsets]; linarith

end EqualizerHeightBounds

namespace EqualizerHeightBounds

variable {h : LocalExpansionData L} {c : PermutingSymmetry h.toExt}

theorem norm_from_zero_nonneg (x : h.W.M.F) : 0 ≤ norm2 x := dist_nonneg

theorem iterate {boxDefectBound : ℝ} (hB : h.BoxDefectLowerBound boxDefectBound) (hExpNonneg3 : 0 ≤ boxDefectBound) (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L))
    {w : h.W.M.F} {I : Finset CoordSlot} {δ r Λ : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r) (hLambdaNonneg : 0 ≤ Λ)
    (hw : h.isFiniteBasic w) (hI : SupportedOn I w) (hM : GridBounded w δ r) (k : ℕ)
    (hk : ∀ j < k, Real.log (2 * (2 ^ j * r) / δ) ≤ Λ) :
    ∃ (m : h.W.M.F) (I' : Finset CoordSlot), h.isFiniteBasic m ∧ SupportedOn I' m ∧ GridBounded m δ (2 ^ k * r) ∧
      heightMinusLocalOffsets S s m ≤ 2 ^ k * heightMinusLocalOffsets S s w + k * 2 ^ k * (boxDefectBound * r * Λ) ∧
      norm2 (fixedProj m) ≤ 2 ^ k * norm2 (fixedProj w) ∧ norm2 m ^ 2 ≤ 2 ^ k * norm2 w ^ 2 + 4 ^ k * norm2 (fixedProj w) ^ 2 := by
  induction k with
  | zero => exact ⟨w, I, hw, hI, by simpa using hM, by simp, by simp, by simp; positivity⟩
  | succ k ih =>
    obtain ⟨m, I', hm, hI', hMLe, hs, hp, hn⟩ := ih fun j hj => hk j (by omega)
    have hr : 0 < r := lt_of_lt_of_le hδ hδr
    have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hDeltaLeTwoPowMulR : δ ≤ 2 ^ k * r := le_trans hδr (le_mul_of_one_le_left hr.le hOneLeTwoPow)
    obtain ⟨m', I'', hm', hNextIndexSet, hNextMLe, hs', hp', hn'⟩ := EqualizerDoubling.exists_grid_approx_with_norm_bounds hB S s hδ hDeltaLeTwoPowMulR hm hI' hMLe
    have e2 : (2 : ℝ) ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    have hFourPow2 : (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 := pow_succ 4 k
    have hTwoPowSq : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    refine ⟨m', I'', hm', hNextIndexSet, ?_, ?_, ?_, ?_⟩
    · rw [e2]; convert hNextMLe using 1; ring
    · have hl := hk k (lt_add_one k)
      have h0 : 0 ≤ boxDefectBound * (2 ^ k * r) := by positivity
      have hX : boxDefectBound * (2 ^ k * r) * Real.log (2 * (2 ^ k * r) / δ) ≤ 2 ^ k * (boxDefectBound * r * Λ) := by
        have := mul_le_mul_of_nonneg_left hl h0
        linarith
      have hScaledProductNonneg : 0 ≤ 2 ^ k * (boxDefectBound * r * Λ) := by positivity
      rw [e2]; push_cast
      nlinarith
    · rw [e2]; nlinarith
    · have hq : norm2 (fixedProj m) ^ 2 ≤ 4 ^ k * norm2 (fixedProj w) ^ 2 := by
        have := pow_le_pow_left₀ (norm_from_zero_nonneg (fixedProj m)) hp 2
        rw [mul_pow, hTwoPowSq] at this
        exact this
      rw [e2, hFourPow2]; nlinarith

end EqualizerHeightBounds

theorem exists_diagonal_equalizer_bounds : ∃ C : ℝ, 0 < C ∧ ∀ (h : LocalExpansionData L) (boxDefectBound : ℝ) (m0 : ℕ), BoxEstimates h boxDefectBound m0 →
    ∀ (c : PermutingSymmetry h.toExt) (S : ∀ p : Place2 L, ImportedHeightTransferSite h c p) (s : Finset (Place2 L)) (y : h.W.M.F) (R B : ℝ),
      h.IsRat y R B → 1 ≤ R → norm2 (fixedProj y) * (1 + doubleLowerThreshold S s) ≤ 1 →
        -(C * boxDefectBound * R * Real.log (2 * R * (1 + doubleLowerThreshold S s)) ^ 2) ≤ heightMinusLocalOffsets S s y ∧ heightMinusLocalOffsets S s y ≤ h.integratedScore y + 1 := by
  obtain ⟨C, hC, hnum⟩ := EqualizerDoubling.exists_doubling_steps_log_sq_bound
  refine ⟨C, hC, ?_⟩
  intro h boxDefectBound m0 hL c S s y R B hy hR hpr
  have hThresholdNonneg : 0 ≤ doubleLowerThreshold S s := EqualizerHeightBounds.double_lower_threshold_nonneg S s
  have hFixedY2 := EqualizerHeightBounds.norm_from_zero_nonneg (h := h) (fixedProj y)
  have hProjNormMulThresholdLe : norm2 (fixedProj y) * doubleLowerThreshold S s ≤ 1 := by nlinarith
  refine ⟨?_, by have := EqualizerHeightBounds.diagonal_equalizer_le_height_add S s hy.mean; linarith⟩
  set Θ := doubleLowerThreshold S s with hΘ
  have hExpNonneg3 : 100 ≤ boxDefectBound := hL.hundred
  obtain ⟨ν, hN, hbound⟩ := hnum R Θ boxDefectBound hR hThresholdNonneg hExpNonneg3
  set δ : ℝ := 1 / (1 + Θ) with hDeltaEq8
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hDeltaEq8, div_le_one (by linarith)]; linarith
  have hDeltaThetaLeOne : δ * Θ ≤ 1 := by
    rw [hDeltaEq8, one_div, inv_mul_le_iff₀ (by linarith)]; linarith
  have hy' : h.IsRat y R (h.integratedScore y) := ⟨hy.fin, hy.mean, hy.range, le_rfl⟩
  obtain ⟨w, hw, hDiscreteBounds, hHtBound, hVariance, -⟩ := Discretization.discretize hy' hδ (show R + 2 * δ ≤ 3 * R by linarith)
  obtain ⟨I, hI⟩ := ZeroEstimates.Field.Quantitative2.FiniteBasic.exists_support_of_finiteBasic h.toExt hw
  have hGrid : GridBounded w δ (3 * R) := FiltrationBounds3.grid_bounded_of_discrete_bounded h hDiscreteBounds le_rfl
  set Λ := Real.log (2 ^ (ν + 1) * (3 * R) * (1 + Θ)) with hLambdaDef
  have hLambdaNonneg : 0 ≤ Λ := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 ^ (ν + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this (by linarith))
      (by linarith)
  have hLogLeLambda : ∀ j < ν, Real.log (2 * (2 ^ j * (3 * R)) / δ) ≤ Λ := by
    intro j hj
    apply Real.log_le_log (by positivity)
    have e : 2 * (2 ^ j * (3 * R)) / δ = 2 ^ (j + 1) * (3 * R) * (1 + Θ) := by
      rw [hDeltaEq8]; field_simp; ring
    rw [e]
    have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ (ν + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : 0 ≤ 3 * R * (1 + Θ) := by positivity
    nlinarith
  obtain ⟨m, -, hm, -, -, hs, -, hn⟩ :=
    EqualizerHeightBounds.iterate hL.box (by linarith) S s hδ (by linarith) hLambdaNonneg hw hI hGrid ν hLogLeLambda
  have hMassEqOne := Discretization.mass_eq_one h.toExt
  have hNormWLe : norm2 w ≤ 3 * R := PrimeCoordinates.GenericFiberSampling.norm_le_of_bounded2 hMassEqOne (by linarith) hDiscreteBounds.2
  have hNormWNonneg := EqualizerHeightBounds.norm_from_zero_nonneg (h := h) w
  have hProjNormWLe : norm2 (fixedProj w) ≤ norm2 (fixedProj y) + 2 * δ := by
    have := ZeroEstimates.Field.PointDataLemmas.norm_fixedProj_le_add_dist h.toExt w y
    linarith
  have hProjNormWNonneg := EqualizerHeightBounds.norm_from_zero_nonneg (h := h) (fixedProj w)
  have hNormFixedLe : norm2 (fixedProj w) * Θ ≤ 3 := by nlinarith
  set N : ℝ := 2 ^ ν with hNEq3
  have hNPos : 0 < N := by positivity
  have hFourPow2 : (4 : ℝ) ^ ν = N ^ 2 := by rw [hNEq3, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hFourPow2] at hn
  set sqrtN := Real.sqrt N with hBoxAvgDef
  have hsN : sqrtN ^ 2 = N := Real.sq_sqrt hNPos.le
  have hSqrtNNonneg : 0 ≤ sqrtN := Real.sqrt_nonneg N
  have hY : 3 * R * (1 + Θ) ≤ sqrtN := by
    have := Real.abs_le_sqrt hN
    rwa [abs_of_nonneg (by positivity)] at this
  have hnm : norm2 m ≤ sqrtN * (3 * R) + N * norm2 (fixedProj w) := by
    have hm0 := EqualizerHeightBounds.norm_from_zero_nonneg (h := h) m
    have hsq : norm2 m ^ 2 ≤ (sqrtN * (3 * R) + N * norm2 (fixedProj w)) ^ 2 := by
      have : N * norm2 w ^ 2 ≤ N * (3 * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hNPos.le
        exact pow_le_pow_left₀ hNormWNonneg hNormWLe 2
      nlinarith [mul_nonneg (mul_nonneg hSqrtNNonneg (by linarith : (0 : ℝ) ≤ 3 * R)) (mul_nonneg hNPos.le hProjNormWNonneg)]
    exact (pow_le_pow_iff_left₀ hm0 (by positivity) two_ne_zero).1 hsq
  have hNormMMulThetaLe : norm2 m * Θ ≤ 4 * N := by
    have h1 : sqrtN * (3 * R) * Θ ≤ N := by
      have : 3 * R * Θ ≤ sqrtN := by nlinarith
      calc sqrtN * (3 * R) * Θ = sqrtN * (3 * R * Θ) := by ring
        _ ≤ sqrtN * sqrtN := mul_le_mul_of_nonneg_left this hSqrtNNonneg
        _ = N := by rw [← hsN]; ring
    have h2 : N * norm2 (fixedProj w) * Θ ≤ 3 * N := by
      have := mul_le_mul_of_nonneg_left hNormFixedLe hNPos.le
      linarith
    have := mul_le_mul_of_nonneg_right hnm hThresholdNonneg
    linarith
  have hEqualizerAux := EqualizerHeightBounds.neg_mul_threshold_le_equalizer S s hm
  have hScaledEqualizerNonneg : 0 ≤ N * (heightMinusLocalOffsets S s w + 4 + ν * (boxDefectBound * (3 * R) * Λ)) := by linarith
  have hEqualizerLower : -(4 + ν * (boxDefectBound * (3 * R) * Λ)) ≤ heightMinusLocalOffsets S s w := by
    have := (mul_nonneg_iff_of_pos_left hNPos).1 hScaledEqualizerNonneg
    linarith
  have hyw : heightMinusLocalOffsets S s w - heightMinusLocalOffsets S s y ≤ 2 := by
    have := EqualizerHeightBounds.diagonalEqualizer_sub_le_height_sub S s y w
    have hd : dist y w * Θ ≤ 2 * δ * Θ := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_right hVariance hThresholdNonneg
    linarith
  linarith

end ZetaTheory.ImportedHeightTransferSite
