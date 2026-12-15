/- Reading edition
Combines estimates over a finite set of affine points with bounds involving opposite
filtrations to obtain a Gram lower bound with explicit errors.
-/

module
public import P.ZeroEstimates.F.FinitePointGramComparison

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field.LowerBound

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

set_option maxHeartbeats 800000 in
theorem gram_lower_of_finite_point_estimates (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (loNN HI δ a₀ : ℝ≥0) (hLoCoe3 : 0 < loNN) (hPreserve2 : 0 < HI) (hHiLeCardLoHalf : (HI : ℝ) ≤ V.card * loNN / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha₀ : 0 < a₀) (haZeroLeLo : a₀ ≤ loNN)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' hVal9 : M.F} (hT : Filtration2.IsOpposite T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, hVal9 ⊞₂ Fs v = T) (baseAndLeftWeightMass hDigitSumMem mX' mY' N U e : ℝ)
    (hΦ : ∀ v ∈ V, norm2 (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, norm2 (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ pairing2 (Φ v) (u v))
    {ξ η : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) (hη : η.HasFiniteDegree2) (hXiSq : norm2 ξ ^ 2 ≤ N + o₁) (hEtaSq2 : norm2 η ^ 2 ≤ U + o₁)
    (hPairingInftyLower : HI * hDigitSumMem - o ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • hVal9) ξ - ξ.degree4)
    (hPairingInftyLower2 : HI * mY' - o ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • hVal9) η - η.degree4)
    (hPairingDLower : ∀ v ∈ V, loNN * baseAndLeftWeightMass - o ≤ ProjectiveFiltration.localPairing v (loNN • Fs v) ξ)
    (hPairingELower : ∀ v ∈ V, loNN * mX' - o ≤ ProjectiveFiltration.localPairing v (loNN • Fs v) η)
    (hPairingPhiLower : ∀ v ∈ V, (δ * a₀ : ℝ≥0) * N - o ≤ ProjectiveFiltration.localPairing v ((δ * a₀) • Φ v) ξ)
    (hPairingLower : ∀ v ∈ V, a₀ * U - o ≤ ProjectiveFiltration.localPairing v (a₀ • u v) η)
    (hPairingNegLower : -HI * (baseAndLeftWeightMass + hDigitSumMem) - o ≤ HI * pairing2 ξ (ProjectiveFiltration.constantLift _ T'))
    (hGramLower3 : -HI * (mX' + mY') - o ≤ HI * pairing2 η (ProjectiveFiltration.constantLift _ T')) :
    e ≤ pairing2 ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * a₀) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < loNN := by exact_mod_cast hLoCoe3
  have hH : (0 : ℝ) < HI := by exact_mod_cast hPreserve2
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hDeltaLeOne : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hBasePos : (0 : ℝ) < a₀ := by exact_mod_cast ha₀
  obtain ⟨χ, hChiEq⟩ : ∃ χ : FrobeniusProjectiveFiltration p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.HasFiniteDegree2 := hChiEq ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = ProjectiveFiltration.localPairing v z ξ + δ * ProjectiveFiltration.localPairing v z η - ProjectiveFiltration.localPairing v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨center, hCenter⟩ : ∃ center : OnePoint K → M.F, ∀ v,
      g v (loNN • Fs v) ≤ g v (center v) ∧ g v ((δ * a₀) • Φ v) ≤ g v (center v) :=
    ⟨fun v => if g v (loNN • Fs v) ≤ g v ((δ * a₀) • Φ v) then (δ * a₀) • Φ v else loNN • Fs v, fun v => by
      dsimp only
      split_ifs with h
      exacts [⟨h, le_rfl⟩, ⟨le_rfl, (not_le.mp h).le⟩]⟩
  have hVNonempty : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w, hw, hMin⟩ := V.exists_min_image (fun v => g v (center v)) hVNonempty
  have hqc : (V.card : ℝ) * g w (center w) ≤ ∑ v ∈ V, g v (center v) := by
    have := Finset.card_nsmul_le_sum V (fun v => g v (center v)) (g w (center w)) hMin
    rwa [nsmul_eq_mul] at this
  have hsum : ∑ v ∈ V, g v (center v) = ∑ v ∈ V, ProjectiveFiltration.localPairing v (center v) ξ + δ * ∑ v ∈ V, ProjectiveFiltration.localPairing v (center v) η -
      ∑ v ∈ V, ProjectiveFiltration.localPairing v (center v) χ := by
    simp only [hg, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hb := ProjectiveFiltration.finiteDegree_box_and_score_le (insert OnePoint.infty V) (Function.update center OnePoint.infty (HI • hVal9)) hξ (hη.smul δ)
  rw [← hChiEq, ProjectiveFiltration.filtrationScore_smul] at hb
  simp only [filtrationScore_insert_update hV] at hb
  unfold ProjectiveFiltration.filtrationScore at hb
  have h1 := localPairing_sub_degree_le_fiber_gram p OnePoint.infty w (HI • hVal9) hχ
  rw [inner_smul_right2] at h1
  have hDeltaMulBound := mul_le_mul_of_nonneg_left hPairingInftyLower2 hd.le
  have hG : ∑ v ∈ V, g v (center v) ≤ HI * pairing2 (χ.eval2 w) hVal9 - HI * hDigitSumMem - δ * (HI * mY') + o + δ * o := by
    rw [hsum]
    linarith
  have hA := MetricCone.inner_box_left_of_compatible (χ.eval2 w) hVal9 (Fs w)
  rw [hFs w hw] at hA
  have hC := hT.inner_add_inner_nonpos (χ.eval2 w)
  have hD := ProjectiveFiltration.gram_le_gram_genericFiber χ (ProjectiveFiltration.constantLift _ T') w
  rw [ProjectiveFiltration.genericFiber_constantLift] at hD
  have hE := MetricCone.inner_box_left_of_compatible (ProjectiveFiltration.constantLift _ T') ξ (δ • η)
  rw [← hChiEq, inner_smul_right2, inner_comm (ProjectiveFiltration.constantLift _ T') ξ, inner_comm (ProjectiveFiltration.constantLift _ T') η, inner_comm (ProjectiveFiltration.constantLift _ T') χ] at hE
  have hB := ProjectiveFiltration.local_pairing_le_fiber_gram χ w (loNN • Fs w)
  rw [inner_smul_left2, inner_comm (Fs w)] at hB
  have hCenterAtW := (hCenter w).1
  rw [hg] at hCenterAtW
  have hDeltaMulAtW := mul_le_mul_of_nonneg_left (hPairingELower w hw) hd.le
  have hGramLowerAtW : loNN * baseAndLeftWeightMass - o + δ * (loNN * mX' - o) - g w (center w) ≤ loNN * pairing2 (χ.eval2 w) (Fs w) := by
    linarith [hPairingDLower w hw]
  have hGramUpper : pairing2 (χ.eval2 w) hVal9 ≤ -pairing2 ξ (ProjectiveFiltration.constantLift _ T') - δ * pairing2 η (ProjectiveFiltration.constantLift _ T') - pairing2 (χ.eval2 w) (Fs w) := by
    linarith
  have hScaledSumBound := mul_le_mul_of_nonneg_left hG hL.le
  have hScaledGramUpper := mul_le_mul_of_nonneg_left hGramUpper (mul_pos hL hH).le
  have hScaledAuxBound := mul_le_mul_of_nonneg_left hPairingNegLower hL.le
  have hScaledGramLower := mul_le_mul_of_nonneg_left hGramLower3 (mul_pos hL hd).le
  have hScaledLocalBound := mul_le_mul_of_nonneg_left hGramLowerAtW hH.le
  have hWeightedSumBound : (loNN : ℝ) * ∑ v ∈ V, g v (center v) ≤
      2 * (1 + δ) * o * loNN + HI * ((1 + δ) * o + g w (center w)) := by
    linarith
  have hGAtWUpper : g w (center w) ≤ 10 * o :=
    le_ten_mul_error_of_gap_bounds hL (by exact_mod_cast hq) hHiLeCardLoHalf hd.le hDeltaLeOne ho hqc hWeightedSumBound
  have hgt := (hCenter w).2
  rw [hg] at hgt
  have ha := hPairingPhiLower w hw
  push_cast at ha
  have hlip := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm η w (a₀ • u w) ((δ * a₀) • Φ w)
  have hDistSqUpper : dist (a₀ • u w) ((δ * a₀) • Φ w) ^ 2 ≤ (a₀ : ℝ) ^ 2 * U + ((δ : ℝ) * a₀) ^ 2 * N -
      2 * a₀ * (δ * a₀) * e := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, normOf_smul, inner_smul_smul, mul_pow, mul_pow, hu w hw, hΦ w hw, inner_comm (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ a₀ * (δ * a₀) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have hDistDiffSqNonneg := sq_nonneg (dist (a₀ • u w) ((δ * a₀) • Φ w) - a₀ * norm2 η)
  have r1 := mul_le_mul_of_nonneg_left hlip hBasePos.le
  have r2 := mul_le_mul_of_nonneg_left (hPairingLower w hw) hBasePos.le
  have hBaseSqMulBound := mul_le_mul_of_nonneg_left hEtaSq2 (sq_nonneg (a₀ : ℝ))
  have hCrossTermLower : a₀ * (δ * a₀) * e - (δ * a₀) ^ 2 * N / 2 - a₀ * o - a₀ ^ 2 * o₁ / 2 ≤
      (a₀ : ℝ) * ProjectiveFiltration.localPairing w ((δ * a₀) • Φ w) η := by
    linarith
  have hcf := ProjectiveFiltration.local_pairing_le_fiber_gram χ w ((δ * a₀) • Φ w)
  rw [inner_smul_left2] at hcf
  have hcs := (le_abs_self _).trans (abs_inner_le_norm_mul_norm (Φ w) (χ.eval2 w))
  rw [ProjectiveFiltration.normFromZero_genericFiber] at hcs
  have hQ : norm2 χ ^ 2 = norm2 ξ ^ 2 + (δ : ℝ) ^ 2 * norm2 η ^ 2 + 2 * δ * pairing2 ξ η := by
    rw [hChiEq, MetricCone.normOf_box_sq, normOf_smul, inner_smul_right2]
    ring
  have hDeltaBaseNonneg : (0 : ℝ) ≤ δ * a₀ := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs hDeltaBaseNonneg
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (norm2 (Φ w)) (norm2 χ)) hDeltaBaseNonneg
  have hLocalUpper : ProjectiveFiltration.localPairing w ((δ * a₀) • Φ w) χ ≤
      δ * a₀ * (N + (norm2 ξ ^ 2 + δ ^ 2 * norm2 η ^ 2 + 2 * δ * pairing2 ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact gram_comparison_of_scalar_bounds hBasePos hd hDeltaLeOne ho ho₁ ha hCrossTermLower hLocalUpper (by linarith) hXiSq hEtaSq2

end ZetaTheory.SmallDigitFold
