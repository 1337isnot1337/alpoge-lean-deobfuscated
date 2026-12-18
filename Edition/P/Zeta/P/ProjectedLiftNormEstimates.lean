/- Reading edition
Combines triangle, squared-norm perturbation and Gram estimates to show that projecting
the lifted approximant gives squared norm and pairing within 1/T of the expected weights,
with controlled path approximation. The name `gram_lift_le_totalWeight` states false
mathematics and cannot be renamed in this module alone: its bound carries an added
error term, so the pairing is not bounded by the total weight alone.
-/

module

public import P.Zeta.P.ProductCompatibilityRescaling
public import P.Zeta.P.ProjectionDistanceBounds
public import P.Zeta.S.ShiftedCellGramSmallness
public import P.ZeroEstimates.V.VanishingWeightGramEstimates
public import P.Zeta.S.StabilizerProjectionApprox

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ProductCompatibleRescaling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

private theorem norm_from_zero_box_add_le {Y : Type*} [MetricSpace Y] [MetricCone Y] [CompleteCATZeroSpace Y] (x y : Y) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h1 := dist_triangle (x ⊞₂ y) x 0
  have h2 : dist (x ⊞₂ y) x = norm2 y := by rw [dist_comm, dist_self_box]
  have h3 : norm2 (x ⊞₂ y) = dist (x ⊞₂ y) 0 := rfl
  have h4 : norm2 x = dist x 0 := rfl
  linarith

private theorem abs_sq_norm_sub_le {Y : Type*} [MetricSpace Y] [MetricCone Y] {a b : Y} {δ : ℝ}
    (h : dist a b ≤ δ) : |norm2 a ^ 2 - norm2 b ^ 2| ≤ δ * (2 * norm2 a + δ) := by
  have h1 : |norm2 a - norm2 b| ≤ δ := (abs_dist_sub_le a b 0).trans h
  have ha := normOf_nonneg a
  have hb := normOf_nonneg b
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  rw [show norm2 a ^ 2 - norm2 b ^ 2 = (norm2 a - norm2 b) * (norm2 a + norm2 b) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ norm2 a + norm2 b)]
  have h2 : norm2 a + norm2 b ≤ 2 * norm2 a + δ := by linarith [(abs_le.1 h1).1]
  exact mul_le_mul h1 h2 (by positivity) hδ

private theorem combined_errors_le_inv {T e δ ε : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 4)⁻¹) (hDeltaLower : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) (hε : ε ≤ (T ^ 4)⁻¹) :
    100 * e * T + 2 * (ε + 100 * e * T) + δ * (6 * √T + δ) ≤ 1 / T ∧ 200 * e * T + √T * δ ≤ 1 / T := by
  have hTPos : 0 < T := by linarith
  set y := (T ^ 4)⁻¹ with hy
  have hy0 : 0 < y := by positivity
  have hyT : y * T = (T ^ 3)⁻¹ := by
    rw [hy, show T ^ 4 = T ^ 3 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ hTPos.ne', mul_one]
  have hInvTCubeLe : 309 * (T ^ 3)⁻¹ ≤ 1 / T := by
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity), show T⁻¹ * T ^ 3 = T ^ 2 by
      field_simp]
    nlinarith
  have hSqrtTLower : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hSqrtNonneg := Real.sqrt_nonneg T
  have h1 : e * T ≤ y * T := mul_le_mul_of_nonneg_right he hTPos.le
  have hy1 : y ≤ y * T := le_mul_of_one_le_right hy0.le (by linarith)
  have hyyLe : y * y ≤ y * T := mul_le_mul_of_nonneg_left (by
    have : y ≤ 1 := by rw [hy]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    linarith) hy0.le
  have h3 : δ * (6 * √T + δ) ≤ y * (6 * T + y) :=
    mul_le_mul hδ (by linarith) (by positivity) hy0.le
  have h4 : √T * δ ≤ T * y := mul_le_mul hSqrtTLower hδ hDeltaLower hTPos.le
  constructor <;> nlinarith

private theorem gram_proj_le_add {w : ZeroEstimates.Setup2} {s : InfiniteDepthScaling} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.VanishingWeights s Q₀ a) (B₀ : SampleDomain → ZMod Q₀) (X : SampleDomain → ZMod q) (hBX : Uniform2 (pair2 B₀ X))
    (hqLeBaseQ : (q : ℝ) ≤ Q₀) (hLogBound : Real.log Q₀ ≤ s.T / 2) {δ ε : ℝ}
    (hd : dist (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)
      (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀) ⊞₂ partitionValue w.A.toEquivariantModel B₀) ≤ δ)
    (hFiBound : pairing2 (J₀.Y (shift2 B₀ (lift2 X))) (partitionValue w.A.toEquivariantModel B₀) ≤ ε) (hε : 0 ≤ ε) :
    |norm2 (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) ^ 2 - crossEnergy s.n a a| ≤
        100 * s.e * s.T + 2 * (ε + 100 * s.e * s.T) + δ * (6 * √s.T + δ) ∧
      totalWeight5 s.n a - 200 * s.e * s.T - √s.T * δ ≤
        pairing2 (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) (partitionValue w.A.toEquivariantModel X) ∧
      pairing2 (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) (partitionValue w.A.toEquivariantModel X) ≤
        pairing2 (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀) (partitionValue w.A.toEquivariantModel X) + √s.T * δ := by
  obtain ⟨hB, hX, hi⟩ := nondegenerate_pair_iff.1 hBX
  obtain ⟨hV, hIndep⟩ : Uniform2 (shift2 B₀ (lift2 X)) ∧ Indep (shift2 B₀ (lift2 X)) X :=
    Indep.shearMatrix hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)
  set V := shift2 B₀ (lift2 X) with hVDef
  set u := J₀.Y V ⊞₂ partitionValue w.A.toEquivariantModel B₀ with hu
  set ζ := stabilizerProj X u with hζ
  have hT := s.hundred_le_T
  have hTPos : 0 < s.T := by linarith
  have hSqrtTLower := Real.sqrt_nonneg s.T
  have hsq : √s.T ^ 2 = s.T := Real.sq_sqrt hTPos.le
  have he := s.tPowInvPos
  have hδ : 0 ≤ δ := dist_nonneg.trans hd
  have hEntropyB : H B₀ = Real.log Q₀ := by rw [Uniform2.H hB, ZMod.card]
  have hEntropyX : H X = Real.log q := by rw [Uniform2.H hX, ZMod.card]
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have hLogQLe10 : Real.log q ≤ Real.log Q₀ := Real.log_le_log (by linarith) hqLeBaseQ
  have hnB : norm2 (partitionValue w.A.toEquivariantModel B₀) ^ 2 = Real.log Q₀ := by rw [normFromZero_partitionElement_sq hB.1, hEntropyB]
  have hNormSqX : norm2 (partitionValue w.A.toEquivariantModel X) ^ 2 = Real.log q := by rw [normFromZero_partitionElement_sq hX.1, hEntropyX]
  have hStab : Invariant2 X ζ := (subcone_projection_estimates (stabilizer_fixed_closed_subcone X).1 (stabilizer_fixed_closed_subcone X).2 u).1
  have hGramZero : pairing2 (partitionValue w.A.toEquivariantModel B₀) ζ = 0 := by
    have h := (indep_product_formulas hi (polar_partitionElement hB.1) DigitPartitionGeometry.zero_inFixedPolar (by rw [box_zero]; exact polar_partitionElement hB.1)
      (partitionElement_fixedByStabilizer hB.1) ((stabilizer_fixed_closed_subcone B₀).1.zero) ((stabilizer_fixed_closed_subcone X).1.zero) hStab).2.1
    simpa using h
  have hcomm : ζ ⊞₂ partitionValue w.A.toEquivariantModel B₀ = partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ := box_comm _ _
  have hNormSqEq5 : norm2 (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ) ^ 2 = Real.log Q₀ + norm2 ζ ^ 2 := by
    rw [normOf_box_sq, hGramZero, hnB]; ring
  have hNormSqU : norm2 u ^ 2 = norm2 (J₀.Y V) ^ 2 + Real.log Q₀ + 2 * pairing2 (J₀.Y V) (partitionValue w.A.toEquivariantModel B₀) := by
    rw [hu, normOf_box_sq, hnB]
  have hd' : dist u (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ) ≤ δ := by rw [← hcomm]; exact hd
  have hr := abs_sq_norm_sub_le hd'
  rw [hNormSqEq5] at hr
  have hJBound := J₀.normSq_sub_crossEnergy_le w hV
  have hNormLe := J₀.norm_le_of_boundedBy w hV
  have hJEst := J₀.gram_partition_lower_bound w hV hB.1 (by rw [hEntropyB]; linarith)
  have hNormBLe : norm2 (partitionValue w.A.toEquivariantModel B₀) ≤ √s.T := by
    rw [← Real.sqrt_sq (normOf_nonneg _), hnB]; exact Real.sqrt_le_sqrt (by linarith)
  have hNormXLe : norm2 (partitionValue w.A.toEquivariantModel X) ≤ √s.T := by
    rw [← Real.sqrt_sq (normOf_nonneg _), hNormSqX]; exact Real.sqrt_le_sqrt (by linarith)
  have hNormULe : norm2 u ≤ 3 * √s.T := by
    have := norm_from_zero_box_add_le (J₀.Y V) (partitionValue w.A.toEquivariantModel B₀)
    rw [← hu] at this
    linarith
  have hr' : |norm2 u ^ 2 - (Real.log Q₀ + norm2 ζ ^ 2)| ≤ δ * (6 * √s.T + δ) :=
    hr.trans (mul_le_mul_of_nonneg_left (by linarith) hδ)
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le] at hJBound hr' ⊢
    constructor <;> linarith
  ·
    have hLP : Loc (pair2 B₀ X) := hBX.1
    have hPairSplit : partitionValue w.A.toEquivariantModel (pair2 B₀ X) = partitionValue w.A.toEquivariantModel B₀ ⊞₂ partitionValue w.A.toEquivariantModel X := (partitionElement_pair_of_indep hi).1
    have hPartEq2 : partitionValue w.A.toEquivariantModel (pair2 B₀ X) = partitionValue w.A.toEquivariantModel V ⊞₂ partitionValue w.A.toEquivariantModel X := by
      rw [← (partitionElement_pair_of_indep hIndep).1]
      refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
      · simp only [pair2, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        have h1 := h.1
        simp only [hVDef, shift2, lift2] at h1
        rw [h.2] at h1
        exact add_right_cancel h1
      · simp only [pair2, Prod.mk.injEq] at h ⊢
        refine ⟨?_, h.2⟩
        simp only [hVDef, shift2, lift2]
        rw [h.1, h.2]
    have hGramSum : pairing2 (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ) (partitionValue w.A.toEquivariantModel B₀ ⊞₂ partitionValue w.A.toEquivariantModel X) = Real.log Q₀ + pairing2 ζ (partitionValue w.A.toEquivariantModel X) := by
      have h2 : InFixedPolar (partitionValue w.A.toEquivariantModel B₀ ⊞₂ partitionValue w.A.toEquivariantModel B₀) := by
        have h2' := (polar_partitionElement (W := w.A.toEquivariantModel) hB.1).smul 2
        have e2 : (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel B₀ = partitionValue w.A.toEquivariantModel B₀ ⊞₂ partitionValue w.A.toEquivariantModel B₀ := by
          rw [show (2 : ℝ≥0) = 1 + 1 by norm_num, ← smul_box_smul_same, one_smul]
        rwa [e2] at h2'
      have h := (indep_product_formulas hi (polar_partitionElement hB.1) (polar_partitionElement hB.1) h2 (partitionElement_fixedByStabilizer hB.1) (partitionElement_fixedByStabilizer hB.1) hStab (partitionElement_fixedByStabilizer hX.1)).2.1
      rw [h, inner_self, hnB]
    have hGramPairB : pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) (partitionValue w.A.toEquivariantModel B₀) = Real.log Q₀ := by
      rw [gram_partitionElement_of_coarser hLP (fun ω ω' h => by simp only [pair2, Prod.mk.injEq] at h; exact h.1), hEntropyB]
    have hsup : pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) (J₀.Y V) + pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) (partitionValue w.A.toEquivariantModel B₀) ≤
        pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) u := inner_box_left_of_compatible _ _ _
    have hInnerBoxSplitLe := inner_box_left_of_compatible (J₀.Y V) (partitionValue w.A.toEquivariantModel V) (partitionValue w.A.toEquivariantModel X)
    have eA : pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) (J₀.Y V) = pairing2 (J₀.Y V) (partitionValue w.A.toEquivariantModel V ⊞₂ partitionValue w.A.toEquivariantModel X) := by rw [inner_comm, hPartEq2]
    have hJAux := J₀.gram_partition_near_totalWeight w hV
    have hJX := J₀.gram_partition_lower_bound w hV hX.1 (by rw [hEntropyX]; linarith)
    have hNormPairLe : norm2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) ≤ √s.T := by
      rw [hPairSplit, ← Real.sqrt_sq (normOf_nonneg _), normOf_box_sq, hnB, hNormSqX, (partitionElement_pair_of_indep hi).2]
      exact Real.sqrt_le_sqrt (by linarith)
    have hInnerBound := abs_inner_sub_le_norm_mul_dist (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) u (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ)
    have hInnerDiff : |pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) u - pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      hInnerBound.trans (mul_le_mul hNormPairLe hd' dist_nonneg hSqrtTLower)
    have hGramPairSum : pairing2 (partitionValue w.A.toEquivariantModel (pair2 B₀ X)) (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ) = Real.log Q₀ + pairing2 ζ (partitionValue w.A.toEquivariantModel X) := by
      rw [inner_comm, hPairSplit, hGramSum]
    rw [abs_le] at hJAux hInnerDiff
    linarith [hJAux.1, hInnerDiff.1]
  · have hGramCross : pairing2 (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ) (partitionValue w.A.toEquivariantModel X) = pairing2 ζ (partitionValue w.A.toEquivariantModel X) := DigitPartitions.gram_box_indep hi (polar_partitionElement hB.1) (partitionElement_fixedByStabilizer hB.1) hStab (partitionElement_fixedByStabilizer hX.1)
    have hInnerBound := abs_inner_sub_le_norm_mul_dist (partitionValue w.A.toEquivariantModel X) u (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ)
    have hInnerDiff : |pairing2 (partitionValue w.A.toEquivariantModel X) u - pairing2 (partitionValue w.A.toEquivariantModel X) (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ)| ≤ √s.T * δ :=
      hInnerBound.trans (mul_le_mul hNormXLe hd' dist_nonneg hSqrtTLower)
    rw [inner_comm (partitionValue w.A.toEquivariantModel X) u, inner_comm (partitionValue w.A.toEquivariantModel X) (partitionValue w.A.toEquivariantModel B₀ ⊞₂ ζ), hGramCross] at hInnerDiff
    rw [abs_le] at hInnerDiff
    linarith [hInnerDiff.1]

private theorem small_error_le_inv_T {T e δ : ℝ} (hT : 100 ≤ T) (he : e ≤ (T ^ 5)⁻¹) (hDeltaLower : 0 ≤ δ)
    (hδ : δ ≤ (T ^ 4)⁻¹) : 100 * e * T ^ 2 + √T * δ ≤ 1 / T := by
  have hTPos : 0 < T := by linarith
  have hSqrtTLower : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have h1 : 100 * e * T ^ 2 ≤ 100 * (T ^ 5)⁻¹ * T ^ 2 := by gcongr
  have h2 : √T * δ ≤ T * (T ^ 4)⁻¹ := mul_le_mul hSqrtTLower hδ hDeltaLower hTPos.le
  have e1 : 100 * (T ^ 5)⁻¹ * T ^ 2 = 100 / T ^ 3 := by field_simp
  have e2 : T * (T ^ 4)⁻¹ = 1 / T ^ 3 := by field_simp
  have hDivCubeLe : 101 / T ^ 3 ≤ 1 / T := by
    rw [div_le_div_iff₀ (by positivity) hTPos]
    nlinarith
  rw [e1] at h1
  rw [e2] at h2
  have : 100 / T ^ 3 + 1 / T ^ 3 = 101 / T ^ 3 := by ring
  linarith

private theorem gram_lift_le_totalWeight (w : ZeroEstimates.Setup2) {s : InfiniteDepthScaling} {Q₀ q : ℕ} [NeZero Q₀] [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J₀ : w.VanishingWeights s Q₀ a) (B₀ : SampleDomain → ZMod Q₀) (X : SampleDomain → ZMod q) (hBX : Uniform2 (pair2 B₀ X))
    (hq : Real.log q ≤ s.T ^ 2) :
    pairing2 (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀) (partitionValue w.A.toEquivariantModel X) ≤
      totalWeight5 s.n a + 100 * s.e * s.T ^ 2 := by
  obtain ⟨hB, hX, hi⟩ := nondegenerate_pair_iff.1 hBX
  obtain ⟨-, -, hi'⟩ := nondegenerate_pair_iff.1 hBX.swap
  have hV : Uniform2 (shift2 B₀ (lift2 X)) :=
    (Indep.shearMatrix hB hi fun c => Equiv.addRight (((c.val : ℕ) : ℤ) : ZMod Q₀)).1
  obtain ⟨B, hBSpec, hoff⟩ := Uniform2.exists_representative_of_blocks hX hi'
  have htop : B.top w.A.toEquivariantModel = partitionValue w.A.toEquivariantModel X := hBSpec.top
  have hTopNormLe : norm2 (B.top w.A.toEquivariantModel) ^ 2 ≤ s.T ^ 2 := by
    rw [htop, normFromZero_partitionElement_sq hX.1, Uniform2.H hX, ZMod.card]
    exact hq
  have h1 := J₀.gram_signedDigit_lower_bound w hV B hTopNormLe
  have hTopSum : B.top w.A.toEquivariantModel ⊞₂ B.neg2 w.A.toEquivariantModel = 0 := B.of_equiv2
  have h2 := inner_box_left_of_compatible (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀) (B.top w.A.toEquivariantModel)
    (B.neg2 w.A.toEquivariantModel)
  rw [hTopSum, inner_zero_right2, htop] at h2
  have h3 := inner_box_left_of_compatible (B.neg2 w.A.toEquivariantModel) (J₀.Y (shift2 B₀ (lift2 X))) (partitionValue w.A.toEquivariantModel B₀)
  have h4 : pairing2 (partitionValue w.A.toEquivariantModel B₀) (B.neg2 w.A.toEquivariantModel) = 0 := by
    have hk : Filtration2.CancelsOnSteps (B.top w.A.toEquivariantModel) (B.neg2 w.A.toEquivariantModel) (partitionValue w.A.toEquivariantModel B₀) :=
      SignedDigitExpansion.cancelsOnSteps_of_adapted (Invariant2.agreeOff (partitionElement_fixedByStabilizer hB.1) hoff)
    have h5 := (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero B.of_equiv2 _).1 hk
    have h0 : pairing2 (partitionValue w.A.toEquivariantModel B₀) (partitionValue w.A.toEquivariantModel X) = 0 := (partitionElement_pair_of_indep hi).2
    rw [htop] at h5
    linarith
  rw [inner_comm (B.neg2 w.A.toEquivariantModel) (J₀.Y (shift2 B₀ (lift2 X))),
    inner_comm (B.neg2 w.A.toEquivariantModel) (partitionValue w.A.toEquivariantModel B₀), h4,
    inner_comm (B.neg2 w.A.toEquivariantModel)] at h3
  linarith

theorem projected_lift_estimates (hS : BandApproximantExists) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (s : InfiniteDepthScaling) (g : ExtendedGridPoint) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      ProductCompatibility c s g q₀ l L m a q →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * s.T ^ c ≤ Q₀ → Real.log Q₀ ≤ s.T / 2 →
      ∀ (J₀ : w.VanishingWeights s Q₀ a) (B₀ : SampleDomain → ZMod Q₀) (X : SampleDomain → ZMod q), Uniform2 (pair2 B₀ X) →
        |norm2 (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) ^ 2 - crossEnergy s.n a a| ≤ 1 / s.T ∧
        |pairing2 (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) (partitionValue w.A.toEquivariantModel X) - totalWeight5 s.n a| ≤
          1 / s.T ∧
        w.PathApproximation (stabilizerProj X (J₀.Y (shift2 B₀ (lift2 X)) ⊞₂ partitionValue w.A.toEquivariantModel B₀)) (s.G ^ 10) (s.G ^ 10) (1 / s.T) := by
  obtain ⟨cS, hSt⟩ := proj_dist_le_inv_pow hS 4
  obtain ⟨cF, hFi⟩ := ZetaTheory.SelectedCoordinatePairs.gram_shifted_cell_partition_small hS 4
  refine ⟨cS + cF + 20, ?_⟩
  intro w s g q₀ l L m a q _ hLevelSet Q₀ _ hQ hLogQ J₀ B₀ X hBX
  have hT := s.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ s.T := by linarith
  have hPowerBound : ∀ j, j ≤ cS + cF + 20 → s.T ^ j ≤ s.T ^ (cS + cF + 20) := fun j hj => pow_le_pow_right₀ hOneLeT hj
  have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hqPowLe : ∀ j, j ≤ cS + cF + 20 → (q : ℝ) * s.T ^ j ≤ Q₀ := fun j hj =>
    (mul_le_mul_of_nonneg_left (hPowerBound j hj) hqNonneg).trans hQ
  have hd := hSt w s g q₀ l L m a q (hLevelSet.mono (by omega)) Q₀ (hqPowLe cS (by omega)) hLogQ J₀ B₀ X hBX
  obtain ⟨hR, hG, hq₀, hQ0LeT, hlLeL, hL, hm, hst, hle, hon, hJoin, hq, hLogQBound⟩ := hLevelSet
  have hβ : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hR.2.2.2.1
  have hOneLeBetaT : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ hOneLeT
  have hFiBound := hFi w s g (ScaleConditions2.mono (by omega) hR) ((pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hG) q₀ hq₀ hQ0LeT
    l L hlLeL hL a m hm hst hle hon hJoin q
    ((mul_le_mul_of_nonneg_left (hPowerBound cF (by omega)) (by positivity)).trans hq) Q₀ (hqPowLe 10 (by omega)) hLogQ
    J₀ B₀ X hBX
  have he : s.e ≤ (s.T ^ (cS + cF + 20))⁻¹ := hR.1.1
  have hEpsT5 : s.e ≤ (s.T ^ 5)⁻¹ := he.trans (inv_anti₀ (by positivity) (hPowerBound 5 (by omega)))
  have hEpsT4 : s.e ≤ (s.T ^ 4)⁻¹ :=
    hEpsT5.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hqLeBaseQ : (q : ℝ) ≤ Q₀ := (le_mul_of_one_le_right hqNonneg (one_le_pow₀ hOneLeT)).trans hQ
  obtain ⟨hn, hlo, hPairingLeAddError⟩ := gram_proj_le_add J₀ B₀ X hBX hqLeBaseQ hLogQ hd hFiBound (by positivity)
  have hLogQLe : Real.log q ≤ s.T ^ 2 := by nlinarith
  have hEstimate := gram_lift_le_totalWeight w J₀ B₀ X hBX hLogQLe
  obtain ⟨hPullback, hSecondErrorLeInvT⟩ := combined_errors_le_inv hT hEpsT4 (by positivity) le_rfl le_rfl
  have hBaseBound := small_error_le_inv_T hT hEpsT5 (by positivity) le_rfl
  refine ⟨hn.trans hPullback, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have hTPowLeG : s.T ^ 20 ≤ s.G :=
    (pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hβ) 20).trans
      ((pow_le_pow_right₀ hOneLeBetaT (by omega)).trans hG)
  have hEpsT2 : s.e ≤ (s.T ^ 2)⁻¹ :=
    hEpsT5.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  exact ZetaTheory.StabilizerProjection.stabilizer_projection_pathApprox w s hTPowLeG hEpsT2 hLogQ J₀ B₀ X hBX

end ZetaTheory.ProductCompatibleRescaling
