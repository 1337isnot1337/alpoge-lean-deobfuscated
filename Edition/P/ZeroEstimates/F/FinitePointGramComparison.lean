/- Reading edition
Combines filtration score updates and numerical estimates to compare a common lower bound
for pointwise Gram pairings with a projective Gram pairing up to explicit errors.
-/

module
public import P.ZeroEstimates.L.LocalPairingVersusGenericFiber

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates.Field.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem filtrationScore_insert_update {Λ : FrobeniusData K} {N : Finset (OnePoint K)} {s : OnePoint K} (hs : s ∉ N)
    (z : OnePoint K → M.F) (x : M.F) (ξ : ProjectiveFiltration Λ M) [DecidableEq (OnePoint K)] :
    ProjectiveFiltration.filtrationScore (insert s N) (Function.update z s x) ξ = ProjectiveFiltration.filtrationScore N z ξ + ProjectiveFiltration.localPairing s x ξ := by
  unfold ProjectiveFiltration.filtrationScore
  rw [Finset.sum_insert hs, Function.update_self]
  have h : ∑ w ∈ N, ProjectiveFiltration.localPairing w (Function.update z s x w) ξ = ∑ w ∈ N, ProjectiveFiltration.localPairing w (z w) ξ :=
    Finset.sum_congr rfl fun w hw => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hw hs)]
  rw [h]
  ring

theorem le_ten_mul_error_of_gap_bounds {L H q δ o G c : ℝ} (hL : 0 < L) (hq : 1 ≤ q) (hH : H ≤ q * L / 2) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (ho : 0 ≤ o) (hqc : q * c ≤ G) (hG : L * G ≤ 2 * (1 + δ) * o * L + H * ((1 + δ) * o + c)) : c ≤ 10 * o := by
  by_contra hc
  push_neg at hc
  have hQPos : 0 < q := by linarith
  have h1 : q * (10 * o) < q * c := mul_lt_mul_of_pos_left hc hQPos
  have h2 : 0 ≤ (q - 1) * o := mul_nonneg (by linarith) ho
  have h3 : 0 ≤ (1 - δ) * o := mul_nonneg (by linarith) ho
  have h4 : 0 ≤ q * ((1 - δ) * o) := mul_nonneg hQPos.le h3
  have hX : 0 < q * c / 2 - 2 * (1 + δ) * o - q * (1 + δ) * o / 2 := by nlinarith
  have hLXPos := mul_pos hL hX
  have h5 : L * (q * c) ≤ L * G := mul_le_mul_of_nonneg_left hqc hL.le
  have hHMulLeHalfQLMul : H * ((1 + δ) * o + c) ≤ q * L / 2 * ((1 + δ) * o + c) :=
    mul_le_mul_of_nonneg_right hH (by nlinarith)
  nlinarith

theorem gram_comparison_of_scalar_bounds {L δ o o₁ N U e P normTerm pPrime pAux S sPrime : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ho : 0 ≤ o)
    (ho₁ : 0 ≤ o₁) (ha : δ * L * N - o ≤ pAux)
    (hb : L * (δ * L) * e - (δ * L) ^ 2 * N / 2 - L * o - L ^ 2 * o₁ / 2 ≤ L * S)
    (hc : sPrime ≤ δ * L * (N + (normTerm + δ ^ 2 * pPrime + 2 * δ * P)) / 2) (hd : pAux + δ * S - sPrime ≤ 10 * o)
    (he : normTerm ≤ N + o₁) (hf : pPrime ≤ U + o₁) :
    e ≤ P + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ := by
  have p1 := mul_le_mul_of_nonneg_left hd hL.le
  have p2 := mul_le_mul_of_nonneg_left ha hL.le
  have hDeltaMulBLe := mul_le_mul_of_nonneg_left hb hδ.le
  have hLMulCLe := mul_le_mul_of_nonneg_left hc hL.le
  have hScaledELe := mul_le_mul_of_nonneg_left he (by positivity : (0 : ℝ) ≤ δ * L * L / 2)
  have hScaledFLe := mul_le_mul_of_nonneg_left hf (by positivity : (0 : ℝ) ≤ δ ^ 3 * L ^ 2 / 2)
  have hOneSubDeltaOLNonneg : 0 ≤ (1 - δ) * o * L := mul_nonneg (mul_nonneg (by linarith) ho) hL.le
  have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
  have hDeltaLSqErrorNonneg : 0 ≤ δ * L ^ 2 * o₁ * (1 - δ ^ 2 / 2) := mul_nonneg (by positivity) (by linarith)
  have key : L * (δ ^ 2 * L * e) ≤ L * (δ ^ 2 * L * (P + δ * (N + U) / 2) + 12 * o + 2 * δ * L * o₁) := by
    nlinarith
  have hKeyCancelL := le_of_mul_le_mul_left key hL
  have hpos : 0 < δ ^ 2 * L := by positivity
  have hErrorFractionsEq : 12 * o / (δ ^ 2 * L) + 2 * o₁ / δ = (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    field_simp
  rw [add_assoc, hErrorFractionsEq]
  have : e - (P + δ * (N + U) / 2) ≤ (12 * o + 2 * δ * L * o₁) / (δ ^ 2 * L) := by
    rw [le_div_iff₀ hpos]
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
theorem gram_comparison_over_finite_points (V : Finset (OnePoint K)) (hV : (OnePoint.infty : OnePoint K) ∉ V) (hq : 1 ≤ V.card)
    (loNN HI δ : ℝ≥0) (hLoCoe3 : 0 < loNN) (hPreserve2 : 0 < HI) (hHiLeCardLoHalf : (HI : ℝ) ≤ V.card * loNN / 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {o o₁ : ℝ} (ho : 0 ≤ o) (ho₁ : 0 ≤ o₁) {T T' hVal9 : M.F} (hT : Filtration2.IsOpposite T T') (Fs Φ u : OnePoint K → M.F)
    (hFs : ∀ v ∈ V, hVal9 ⊞₂ Fs v = T) (baseAndLeftWeightMass hDigitSumMem N U e : ℝ)
    (hΦ : ∀ v ∈ V, norm2 (Φ v) ^ 2 = N) (hu : ∀ v ∈ V, norm2 (u v) ^ 2 = U) (he : ∀ v ∈ V, e ≤ pairing2 (Φ v) (u v))
    {ξ η : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) (hη : η.HasFiniteDegree2) (hXiSq : norm2 ξ ^ 2 ≤ N + o₁) (hEtaSq2 : norm2 η ^ 2 ≤ U + o₁)
    (hPairingInftyLower : HI * hDigitSumMem - o ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • hVal9) ξ - ξ.degree4)
    (hPairingInftyLower2 : -o ≤ ProjectiveFiltration.localPairing OnePoint.infty (HI • hVal9) η - η.degree4)
    (hPairingDLower : ∀ v ∈ V, loNN * baseAndLeftWeightMass - o ≤ ProjectiveFiltration.localPairing v (loNN • Fs v) ξ)
    (hPairingELower : ∀ v ∈ V, loNN * U - o ≤ ProjectiveFiltration.localPairing v (loNN • Fs v) η)
    (hPairingPhiLower : ∀ v ∈ V, (δ * loNN : ℝ≥0) * N - o ≤ ProjectiveFiltration.localPairing v ((δ * loNN) • Φ v) ξ)
    (hPairingLower : ∀ v ∈ V, loNN * U - o ≤ ProjectiveFiltration.localPairing v (loNN • u v) η)
    (hPairingNegLower : -HI * (baseAndLeftWeightMass + hDigitSumMem) - o ≤ HI * pairing2 ξ (ProjectiveFiltration.constantLift _ T'))
    (hGramLower3 : -HI * U - o ≤ HI * pairing2 η (ProjectiveFiltration.constantLift _ T')) :
    e ≤ pairing2 ξ η + δ * (N + U) / 2 + 12 * o / (δ ^ 2 * loNN) + 2 * o₁ / δ := by
  classical
  have hL : (0 : ℝ) < loNN := by exact_mod_cast hLoCoe3
  have hH : (0 : ℝ) < HI := by exact_mod_cast hPreserve2
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hDeltaCastLeOne : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  obtain ⟨χ, hChiEq⟩ : ∃ χ : FrobeniusProjectiveFiltration p M, χ = ξ ⊞₂ δ • η := ⟨_, rfl⟩
  have hχ : χ.HasFiniteDegree2 := hChiEq ▸ hξ.box (hη.smul δ)
  obtain ⟨g, hg⟩ : ∃ g : OnePoint K → M.F → ℝ,
      ∀ v z, g v z = ProjectiveFiltration.localPairing v z ξ + δ * ProjectiveFiltration.localPairing v z η - ProjectiveFiltration.localPairing v z χ := ⟨_, fun _ _ => rfl⟩
  obtain ⟨center, hCenter⟩ : ∃ center : OnePoint K → M.F, ∀ v,
      g v (loNN • Fs v) ≤ g v (center v) ∧ g v ((δ * loNN) • Φ v) ≤ g v (center v) :=
    ⟨fun v => if g v (loNN • Fs v) ≤ g v ((δ * loNN) • Φ v) then (δ * loNN) • Φ v else loNN • Fs v, fun v => by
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
  have hDeltaMulLe := mul_le_mul_of_nonneg_left hPairingInftyLower2 hd.le
  have hG : ∑ v ∈ V, g v (center v) ≤ HI * pairing2 (χ.eval2 w) hVal9 - HI * hDigitSumMem + o + δ * o := by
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
  have hGramLower : loNN * baseAndLeftWeightMass - o + δ * (loNN * U - o) - g w (center w) ≤ loNN * pairing2 (χ.eval2 w) (Fs w) := by
    linarith [hPairingDLower w hw]
  have hGramUpper : pairing2 (χ.eval2 w) hVal9 ≤ -pairing2 ξ (ProjectiveFiltration.constantLift _ T') - δ * pairing2 η (ProjectiveFiltration.constantLift _ T') - pairing2 (χ.eval2 w) (Fs w) := by
    linarith
  have hScaledSumBound := mul_le_mul_of_nonneg_left hG hL.le
  have hScaledGramUpper := mul_le_mul_of_nonneg_left hGramUpper (mul_pos hL hH).le
  have hScaledAuxBound := mul_le_mul_of_nonneg_left hPairingNegLower hL.le
  have hScaledGramLower := mul_le_mul_of_nonneg_left hGramLower3 (mul_pos hL hd).le
  have hScaledLocalBound := mul_le_mul_of_nonneg_left hGramLower hH.le
  have hWeightedSumBound : (loNN : ℝ) * ∑ v ∈ V, g v (center v) ≤
      2 * (1 + δ) * o * loNN + HI * ((1 + δ) * o + g w (center w)) := by
    linarith
  have hGAtWUpper : g w (center w) ≤ 10 * o :=
    le_ten_mul_error_of_gap_bounds hL (by exact_mod_cast hq) hHiLeCardLoHalf hd.le hDeltaCastLeOne ho hqc hWeightedSumBound
  have hgt := (hCenter w).2
  rw [hg] at hgt
  have ha := hPairingPhiLower w hw
  push_cast at ha
  have hlip := ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm η w (loNN • u w) ((δ * loNN) • Φ w)
  have hScaledDistSqLe : dist (loNN • u w) ((δ * loNN) • Φ w) ^ 2 ≤ (loNN : ℝ) ^ 2 * U + ((δ : ℝ) * loNN) ^ 2 * N -
      2 * loNN * (δ * loNN) * e := by
    rw [dist_sq_eq_norm_sq_sub_inner, normOf_smul, normOf_smul, inner_smul_smul, mul_pow, mul_pow, hu w hw, hΦ w hw, inner_comm (u w)]
    push_cast
    have := he w hw
    have h0 : (0 : ℝ) ≤ loNN * (δ * loNN) := by positivity
    linarith [mul_le_mul_of_nonneg_left (he w hw) h0]
  have hDistSubNormSqNonneg := sq_nonneg (dist (loNN • u w) ((δ * loNN) • Φ w) - loNN * norm2 η)
  have r1 := mul_le_mul_of_nonneg_left hlip hL.le
  have r2 := mul_le_mul_of_nonneg_left (hPairingLower w hw) hL.le
  have hScaleSqMulLe := mul_le_mul_of_nonneg_left hEtaSq2 (sq_nonneg (loNN : ℝ))
  have hScaledErrorLower : loNN * (δ * loNN) * e - (δ * loNN) ^ 2 * N / 2 - loNN * o - loNN ^ 2 * o₁ / 2 ≤
      (loNN : ℝ) * ProjectiveFiltration.localPairing w ((δ * loNN) • Φ w) η := by
    linarith
  have hcf := ProjectiveFiltration.local_pairing_le_fiber_gram χ w ((δ * loNN) • Φ w)
  rw [inner_smul_left2] at hcf
  have hcs := (le_abs_self _).trans (abs_inner_le_norm_mul_norm (Φ w) (χ.eval2 w))
  rw [ProjectiveFiltration.normFromZero_genericFiber] at hcs
  have hQ : norm2 χ ^ 2 = norm2 ξ ^ 2 + (δ : ℝ) ^ 2 * norm2 η ^ 2 + 2 * δ * pairing2 ξ η := by
    rw [hChiEq, MetricCone.normOf_box_sq, normOf_smul, inner_smul_right2]
    ring
  have hDeltaMulScaleNonneg : (0 : ℝ) ≤ δ * loNN := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcs hDeltaMulScaleNonneg
  have ham := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (norm2 (Φ w)) (norm2 χ)) hDeltaMulScaleNonneg
  have hChiAtScaledPhiLe : ProjectiveFiltration.localPairing w ((δ * loNN) • Φ w) χ ≤
      δ * loNN * (N + (norm2 ξ ^ 2 + δ ^ 2 * norm2 η ^ 2 + 2 * δ * pairing2 ξ η)) / 2 := by
    push_cast at hcf
    rw [hQ, hΦ w hw] at ham
    linarith
  exact gram_comparison_of_scalar_bounds hL hd hDeltaCastLeOne ho ho₁ ha hScaledErrorLower hChiAtScaledPhiLe (by linarith) hXiSq hEtaSq2

end ZeroEstimates.Field.LowerBound
