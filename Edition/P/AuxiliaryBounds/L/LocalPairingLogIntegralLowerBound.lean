/- Reading edition
Gives a lower bound for the local pairing by t times a log integral over a torus conjugate
set, scaled by a factor depending on the level, partition size and window ratio.
-/

module
public import P.AuxiliaryBounds.P.PairedConeRenamingInvariance

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.PairingAverages
open ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone.ConjugateBumpPerturbation

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}


theorem localPairing_ge_logIntegral (hW : StandardWindowConventions) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ admissibleInterval p) {lo hi : ℝ}
    (hlo : 0 < lo) (hUSubsetIcc : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : Uniform2 (pair2 E₁ E₂))
    {v : OnePoint (ZMod p)} (hWitness : v ∉ N) {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis E₁ E₂ v L L') {t : ℝ≥0}
    (ht : (t : ℝ) ≤ hi) :
    t * weightMass p (indicatorWeight U) * (m + 1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L) (averagedProjectiveFiltration S n N U m E₁ E₂) := by
  classical
  rcases eq_or_ne t 0 with rfl | hScalarCondition
  · simp [ProjectiveFiltration.local_pairing_zero_left]
  have hTPos : (0 : ℝ) < t := by exact_mod_cast pos_iff_ne_zero.mpr hScalarCondition
  have hhi : 0 < hi := hTPos.trans_le ht
  set ξ := averagedProjectiveFiltration S n N U m E₁ E₂ with hXiDef
  set ε : ℝ := (N.card : ℝ)⁻¹ with hEpsDef
  set ℓ := weightMass p (indicatorWeight U) with hEllDef
  set κ := weightInner p (indicatorWeight U) (indicatorWeight U) with hKappa4
  have hCardPos : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have hε0 : 0 < ε := inv_pos.mpr hCardPos
  have hInvCardLe : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N.card by omega))
  have hgm : Measurable (indicatorWeight U) := (measurable_real_toNNReal).indicator hU
  have hTorusLeHi : ∀ μ, (indicatorWeight U μ : ℝ) ≤ hi := fun μ => by
    by_cases hμ : μ ∈ U
    · simp only [indicatorWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal']
      exact max_le (hUSubsetIcc hμ).2 hhi.le
    · simp [indicatorWeight, Set.indicator_of_notMem hμ, hhi.le]
  have hgb : ∃ B : ℝ≥0, ∀ μ, indicatorWeight U μ ≤ B := ⟨hi.toNNReal, fun μ => by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hhi.le]; exact hTorusLeHi μ⟩
  have hTorusProp : isAdmissibleWeight p (indicatorWeight U) := by
    have h := (is_window_weight_cut_out (p := p) hgm hgb).1
    rwa [cut_torusConjugate hUI] at h
  have hLoMulLe : ∀ μ, lo * (indicatorWeight U μ : ℝ) ≤ (indicatorWeight U μ : ℝ) * indicatorWeight U μ := fun μ => by
    by_cases hμ : μ ∈ U
    · have h1 : (indicatorWeight U μ : ℝ) = μ := by
        simp only [indicatorWeight, Set.indicator_of_mem hμ, Real.coe_toNNReal']
        exact max_eq_left (hlo.le.trans (hUSubsetIcc hμ).1)
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hUSubsetIcc hμ).1 (hlo.le.trans (hUSubsetIcc hμ).1)
    · simp [indicatorWeight, Set.indicator_of_notMem hμ]
  have hKappaLe : κ ≤ hi * ℓ := by
    rw [hKappa4, hEllDef]
    unfold weightInner weightMass
    rw [← integral_const_mul]
    exact integral_mono (isDecreasingProfile_smul2 hTorusProp hTorusProp) ((integrable_admissibleWeight hTorusProp).const_mul hi) fun μ =>
      mul_le_mul_of_nonneg_right (hTorusLeHi μ) (NNReal.coe_nonneg _)
  have hKappaLo : lo * ℓ ≤ κ := by
    rw [hKappa4, hEllDef]
    unfold weightInner weightMass
    rw [← integral_const_mul]
    exact integral_mono ((integrable_admissibleWeight hTorusProp).const_mul lo) (isDecreasingProfile_smul2 hTorusProp hTorusProp) hLoMulLe
  have hEllNonneg : 0 ≤ ℓ := by
    rw [hEllDef]
    unfold weightMass
    exact integral_nonneg fun μ => NNReal.coe_nonneg _
  set θ : ℝ≥0 := t / hi.toNNReal with hThetaDef
  have hHiToNNReal : (hi.toNNReal : ℝ) = hi := Real.coe_toNNReal _ hhi.le
  have hThetaDef2 : (θ : ℝ) = t / hi := by rw [hThetaDef, NNReal.coe_div, hHiToNNReal]
  have hThetaMulHi : (θ : ℝ) * hi = t := by rw [hThetaDef2]; field_simp
  have hThetaLeOne : θ ≤ 1 := by
    have h : (θ : ℝ) ≤ 1 := by rw [hThetaDef2, div_le_one hhi]; exact ht
    exact_mod_cast h
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
  have hMassAux := decreasing_lowerBump hW hU hUI hm hInvCardLe (n := n)
  obtain ⟨I, hI⟩ := hE.1
  have hIndepPair := IsAdaptedProjectiveBasis.nondegenerate_pair_linear_forms hE hF
  have hL' : Uniform2 L' := Uniform2.snd hIndepPair
  have hFAux := determinedBy_of_frame hF
  have hMassEq : ZeroEstimates.Cone.mass2 p n (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) = (m + ε) * ℓ := by
    unfold ZeroEstimates.Cone.mass2
    rw [ZeroEstimates.RampProfiles.sum_range_piecewise_eq hm _ ℓ (ε * ℓ)]
    · ring
    · intro i
      simp only [partialLayerProfile]
      split_ifs with h1 h2
      · rw [cut_torusConjugate hUI]
      · rw [cut_smul_conj_eq hUI, logIntegral_smul, hEpsDef, hEllDef]
        push_cast
        ring
      · rw [cut_zero]
        unfold weightMass
        simp
  set y' := θ • layeredDigitSum S n (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) L' with hDecomp4
  set z := t • layeredDigitSum S n (prefixProfile n (U.indicator 1)) L with hzDef
  have hGramEq : (hi.toNNReal : ℝ) * pairing2 (partitionValue W L') y' = t * ((m + ε) * ℓ) := by
    rw [hDecomp4, inner_smul_right2, gram_partition_layered_sum_eq_mass S hMassAux hL', hMassEq, hHiToNNReal, ← hThetaMulHi]
    ring
  have hMainAux := norm_averaged_filtration_sq S hW hU hUI hm hk hE
  have key : ∀ M : ℕ, 1 ≤ M → θ * norm2 ξ ^ 2 - t * ((m + ε) * ℓ) - norm2 y' * norm2 ξ / √(M : ℝ) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) z ξ := by
    intro M hM
    obtain ⟨Z, J, hIJ, hZNondeg, hZLocal⟩ := exists_disjoint_uniform_copy (Fin M → ZMod (p ^ n)) I
    have hLocality := Locality.dependsOn_of_copySupport_is hZLocal
    have hind : Indep (pair2 E₁ E₂) Z := indep_of_disjoint_supports hI hLocality hIJ
    have hT : Uniform2 (pair2 (pair2 E₁ E₂) Z) := nondegenerate_pair_iff.2 ⟨hE, hZNondeg, hind⟩
    set copyVec := averagedCombination S n N U m E₁ E₂ hi.toNNReal Z with hRewriteEq
    have heq := averagedCombination_split S hW hU hUI hm hk hE hi.toNNReal hZNondeg hZLocal hI hIJ (N := N)
    have s0 : θ * norm2 ξ ^ 2 ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v)
        (θ • pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v) copyVec := by
      set u := pairedCone S n (complementaryLayerProfile U m (N.card : ℝ≥0)⁻¹) (partialLayerProfile U m (N.card : ℝ≥0)⁻¹) E₁ E₂ v with huEq
      set Φ' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => pairedCone S n (prefixProfile (m + 1) (indicatorWeight U)) (prefixProfile m (indicatorWeight U)) E₁ E₂
        (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w) with hPhiAux
      have hXiDef2 : ξ = (N.card : ℝ≥0)⁻¹ • projectiveLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ' := rfl
      have hCardNeZero : (N.card : ℝ≥0) ≠ 0 := by exact_mod_cast (show N.card ≠ 0 by omega)
      have h2 : 2 ≤ (N.map (embed2 (K := PrimeFieldClosure p) p)).card := by rw [Finset.card_map]; omega
      have hs : embed2 (K := PrimeFieldClosure p) p v ∉ N.map (embed2 (K := PrimeFieldClosure p) p) := by
        rw [Finset.mem_map' ]; exact hWitness
      have hThetaNeZero : θ ≠ 0 := by
        intro h0
        have : (θ : ℝ) * hi = 0 := by rw [h0]; simp
        rw [hThetaMulHi] at this
        exact hScalarCondition (by exact_mod_cast this)
      have hle : (N.card : ℝ) ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_div]
        exact le_div_self (by positivity) (by positivity) (by exact_mod_cast hThetaLeOne)
      have hCardSubLe : ((N.map (embed2 (K := PrimeFieldClosure p) p)).card : ℝ) - 2 ≤ ((N.card / θ : ℝ≥0) : ℝ) := by
        rw [Finset.card_map]; linarith
      have h0 : (N.card : ℝ≥0) / θ ≠ 0 := div_ne_zero hCardNeZero hThetaNeZero
      have hct := gram_div_le_local_pairing p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ' h2 hs ((N.card : ℝ≥0) / θ) hCardSubLe h0 copyVec
      have hEvalEq : supportFiberLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ' (embed2 (K := PrimeFieldClosure p) p v) =
          (N.card : ℝ≥0) • u := cone_sum_window_eq_scaled S hW hU hUI hm hk hE v
      have e1 : ((N.card : ℝ≥0) / θ)⁻¹ • ((N.card : ℝ≥0) • u) = θ • u := by
        rw [smul_smul, inv_div, div_mul_cancel₀ _ hCardNeZero]
      rw [hEvalEq, e1] at hct
      refine le_trans ?_ hct
      have hb' := decreasing_truncated_conj (n := n) hW hU hUI (j := m + 1) (by omega)
      have hAuxBound := decreasing_truncated_conj (n := n) hW hU hUI (j := m) (by omega)
      have hpos : 0 ≤ pairing2 (averagedProjectiveFiltration S n N U m E₁ E₂) (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z)) := by
        rw [inner_comm]
        have hg := avg_gram_le_gram_averaged S hW hU hUI hm hk hE (hi.toNNReal • partitionValue W Z)
        refine le_trans ?_ hg
        exact mul_nonneg (inv_pos.mpr hCardPos).le
          (Finset.sum_nonneg fun w _ => gram_partition_pair_nonneg S hZNondeg.1 _ hb' hAuxBound hE w)
      have hGramSelf := inner_box_left_of_compatible (averagedProjectiveFiltration S n N U m E₁ E₂) (averagedProjectiveFiltration S n N U m E₁ E₂)
        (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z))
      rw [inner_self, ← heq] at hGramSelf
      have hNormSqLe : norm2 ξ ^ 2 ≤ pairing2 ξ copyVec := by
        have h := hGramSelf
        linarith
      have hip : pairing2 (projectiveLimit p (N.map (embed2 (K := PrimeFieldClosure p) p)) Φ') copyVec = N.card * pairing2 ξ copyVec := by
        rw [hXiDef2, inner_smul_left2]
        push_cast
        field_simp
      rw [hip]
      have hThetaPos : (0 : ℝ) < θ := by exact_mod_cast pos_iff_ne_zero.mpr hThetaNeZero
      have hd : (((N.card : ℝ≥0) / θ : ℝ≥0) : ℝ) = (N.card : ℝ) / (θ : ℝ) := by
        rw [NNReal.coe_div]
        norm_cast
      rw [hd, show (N.card : ℝ) * pairing2 ξ copyVec / ((N.card : ℝ) / (θ : ℝ)) = θ * pairing2 ξ copyVec by
        field_simp]
      exact mul_le_mul_of_nonneg_left hNormSqLe hThetaPos.le
    have s1 := localPairing_bound_frame S hW hU hUI hUSubsetIcc hm hk hE hF hThetaMulHi hT.1
      (fun ω ω' h => hFAux.1 ω ω' (congrArg Prod.fst h)) (fun ω ω' h => hFAux.2 ω ω' (congrArg Prod.fst h)) copyVec
      (fixed_averagedCombination_fiber S hW hU hUI hm hE hi.toNNReal hT)
    have s2 := localPairing_pairedCone_estimate S hW hU hUI hlo hUSubsetIcc hm hk hE hF t θ hM hZNondeg hZLocal hI hIJ
    have hMain := localPairing_averaged_bound S hW hU hUI hm hk hE hWitness hF hi.toNNReal t hZNondeg hZLocal hI hIJ
    have hdist : dist copyVec (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z)) ≤ norm2 ξ := by
      rw [hRewriteEq, heq]
      have h := MetricCone.dist_box_eq_of_compatible ξ (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z)) 0 (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z))
      rw [zero_box, dist_self, add_zero] at h
      exact h.trans (le_of_eq rfl)
    have hsq : (0 : ℝ) < √(M : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hM)
    have hd : norm2 y' * dist copyVec (ProjectiveFiltration.constantLift _ (hi.toNNReal • partitionValue W Z)) / √(M : ℝ) ≤ norm2 y' * norm2 ξ / √(M : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (normOf_nonneg _)) hsq.le
    rw [← hGramEq]
    linarith
  have hA : θ * norm2 ξ ^ 2 - t * ((m + ε) * ℓ) ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) z ξ := by
    have hNormProdNonneg : 0 ≤ norm2 y' * norm2 ξ := mul_nonneg (normOf_nonneg _) (normOf_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M, hM⟩ := exists_nat_gt ((norm2 y' * norm2 ξ / δ) ^ 2)
    have h := key (M + 1) (by omega)
    have hsq : norm2 y' * norm2 ξ / δ < √(((M + 1 : ℕ)) : ℝ) := by
      rw [Real.lt_sqrt (div_nonneg hNormProdNonneg hδ.le)]
      push_cast
      linarith
    have hs0 : 0 < √(((M + 1 : ℕ)) : ℝ) := lt_of_le_of_lt (div_nonneg hNormProdNonneg hδ.le) hsq
    have hErrLeDelta : norm2 y' * norm2 ξ / √(((M + 1 : ℕ)) : ℝ) ≤ δ := by
      rw [div_le_iff₀ hs0]
      rw [div_lt_iff₀ hδ] at hsq
      linarith
    linarith
  refine le_trans ?_ hA
  have hn2 : norm2 ξ ^ 2 = (2 * m + 1 - 2 * ε + 2 * ε ^ 2) * κ := hMainAux
  rw [hn2]
  have hLoBound : (t : ℝ) * (lo / hi) * ℓ ≤ θ * κ := by
    have h := mul_le_mul_of_nonneg_left hKappaLo hThetaNonneg
    have e : (θ : ℝ) * (lo * ℓ) = t * (lo / hi) * ℓ := by
      rw [hThetaDef2]; field_simp
    linarith
  have hUpBound : (θ : ℝ) * κ ≤ t * ℓ := by
    have h := mul_le_mul_of_nonneg_left hKappaLe hThetaNonneg
    have e : (θ : ℝ) * (hi * ℓ) = t * ℓ := by
      rw [← hThetaMulHi]; ring
    linarith
  have hKappaNonneg : 0 ≤ κ := (mul_nonneg hlo.le hEllNonneg).trans hKappaLo
  have f1 : 0 ≤ (2 * (m : ℝ) + 1) * (θ * κ - t * (lo / hi) * ℓ) :=
    mul_nonneg (by positivity) (by linarith)
  have f2 : 0 ≤ ε * (t * ℓ - θ * κ) := mul_nonneg hε0.le (by linarith)
  have hEpsSqNonneg : 0 ≤ ε ^ 2 * (θ * κ) := mul_nonneg (sq_nonneg _) (mul_nonneg hThetaNonneg hKappaNonneg)
  nlinarith [f1, f2, hEpsSqNonneg]

end ZeroEstimates.PairingAverages
