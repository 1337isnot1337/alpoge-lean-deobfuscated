/- Reading edition
Combines Gram monotonicity under projection, a squared-distance bound, and an error-budget
inequality to show restricting an option-indexed stage-chain Gram pairing increases it by
at most an inverse power of Z.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.F.FixedPolarBoxSumOrthogonality
public import P.Zeta.R.ReducedFamilyAlmostOrthogonality
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.SliceRestrictionAndDigitInvariance
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_le_gram_proj (E : ZeroDensityData2 L) (x y : E.w.W.M.F) : pairing2 x y ≤ pairing2 (E.S.reduce2 x) (E.S.reduce2 y) := by
  have h1 := ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S x
  have h2 := ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S y
  have h3 := ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S x y
  have h4 : 0 ≤ dist (E.S.reduce2 x) (E.S.reduce2 y) := dist_nonneg
  have h5 : dist (E.S.reduce2 x) (E.S.reduce2 y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h4 h3 2
  show (norm2 x ^ 2 + norm2 y ^ 2 - dist x y ^ 2) / 2 ≤
    (norm2 (E.S.reduce2 x) ^ 2 + norm2 (E.S.reduce2 y) ^ 2 - dist (E.S.reduce2 x) (E.S.reduce2 y) ^ 2) / 2
  rw [h1, h2]
  linarith

theorem dist_le_of_sq_le_sq {X : Type*} [MetricSpace X] {x y : X} {b : ℝ} (hb : 0 ≤ b) (h : dist x y ^ 2 ≤ b ^ 2) :
    dist x y ≤ b :=
  (pow_le_pow_iff_left₀ dist_nonneg hb (by norm_num)).1 h

theorem error_sum_le_inv_Z_pow {Z u eT : ℝ} (κ k : ℕ) (hDataZ : 100 ≤ Z) (hu : u = (Z ^ (k + κ + 3))⁻¹) (he : eT ≤ (Z ^ (k + 2))⁻¹) :
    eT + Z * (2 * u) + Z ^ (κ + 1) * (2 * u) + (Z ^ (κ + 1) + 2 * u) * (2 * u) ≤ (Z ^ k)⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have hOneLeZ : 1 ≤ Z := by linarith
  set w := (Z ^ (k + 2))⁻¹ with hw
  have hsplit : Z ^ (k + κ + 3) = Z ^ (κ + 1) * Z ^ (k + 2) := by rw [← pow_add]; congr 1; omega
  have hP1 : 1 ≤ Z ^ (κ + 1) := one_le_pow₀ hOneLeZ
  have hP0 : 0 < Z ^ (κ + 1) := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hPowMulU : Z ^ (κ + 1) * u = w := by
    rw [hu, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hP0.ne', one_mul]
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huw : u ≤ w := by
    have : u = (Z ^ (κ + 1))⁻¹ * w := by rw [← hPowMulU, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    rw [this]
    exact mul_le_of_le_one_left hw0 (inv_le_one_of_one_le₀ hP1)
  have hZuLe : Z * u ≤ w := by
    rw [← hPowMulU]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeZ (by omega)) hu0
  have hw1 : w ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeZ)
  have hUSqLe : u * u ≤ w := by
    calc u * u ≤ w * 1 := mul_le_mul huw (huw.trans hw1) hu0 hw0
      _ = w := mul_one w
  have hInvPowEq : (Z ^ k)⁻¹ = Z ^ 2 * w := by
    rw [hw, pow_add, mul_inv, ← mul_assoc, mul_comm (Z ^ 2), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hZ2 : (11 : ℝ) ≤ Z ^ 2 := by nlinarith
  rw [hInvPowEq]
  nlinarith [mul_le_mul_of_nonneg_right hZ2 hw0]

theorem chain_gram_restrict_some_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : Option ι → ℕ × ℕ)
      (q : Option ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z)),
      (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ → ProductCompatibility E m r₁ r₂ F F' → AdmissibleStageParameters E m r₁ r₂ t q → E.jointlyNondegenerate X →
      E.gramPairing F F' (fun z => t (some z)) (fun z => q (some z)) (fun z => X (some z)) ≤
        E.gramPairing F F' t q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ReducedFamilyOrthogonality.gram_reduced_none_family_le (L := L) κ (2 * (k + κ + 3))
  obtain ⟨c₂, h₂⟩ := ZeroDensityData2.norm_sum_gather_le (L := L) κ
  obtain ⟨c₃, h₃⟩ := ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨c₁ + c₂ + c₃ + k + 4, ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q _ X hcard hS hP hX
  have hEFirst : E.withinBounds c₁ := hE.mono (by omega)
  have hESecond : E.withinBounds c₂ := hE.mono (by omega)
  have hEMono : E.withinBounds c₃ := hE.mono (by omega)
  obtain ⟨hcR, hZT, -⟩ := hE
  obtain ⟨hm1, hMAux2, hmn, -, hF, hF', -⟩ := hS
  obtain ⟨ht, -, hadm⟩ := hP
  have hU : ∀ z, Uniform2 (X z) := FixedPolarOrthogonality.nondegenerate_of_pi hX
  have hSizeF : ∀ z, E.SizeParams m (E.weightLevelSet (F (t z).1)) (q z) := fun z =>
    ⟨hm1, hmn, hMAux2, SliceDecomposition.hMapLevels E (fun τ j => hF.2.2 _ (ht z).1 τ j), hadm z⟩
  have hSizeRight : ∀ z, E.SizeParams m (E.weightLevelSet (F' (t z).2)) (q z) := fun z =>
    ⟨hm1, hmn, hMAux2, SliceDecomposition.hMapLevels E (fun τ j => hF'.2.2 _ (ht z).2 τ j), hadm z⟩
  have hSizeImp : ∀ {a : GaloisWeightFamily L} {qq : ℕ}, E.SizeParams m a qq → ShiftChainCondition E.w E.sc E.depth6 E.B m a := by
    intro a qq h
    obtain ⟨h1, h2, -, h4, -⟩ := h
    exact ⟨h1, h2, E.g, E.width_params_exist, E.hAdmit, h4⟩
  have outputNode : ∀ {a : GaloisWeightFamily L} (z : Option ι), E.SizeParams m a (q z) → InFixedPolar (E.ℛ.evalOrZero a (q z) (X z)) := by
    intro a z h
    have ht' := hSizeImp h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.outputNode (X z) ht' h5 (hU z)
  have fix : ∀ {a : GaloisWeightFamily L} (z : Option ι), E.SizeParams m a (q z) → Invariant2 (X z) (E.ℛ.evalOrZero a (q z) (X z)) := by
    intro a z h
    have ht' := hSizeImp h
    obtain ⟨-, -, -, -, h5⟩ := h
    exact E.ℛ.fix (X z) ht' h5 (hU z)
  have hsA : E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X =
      E.ℛ.evalOrZero (E.weightLevelSet (F (t none).1)) (q none) (X none) ⊞₂
        E.combinedOutput (fun i => E.weightLevelSet (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) :=
    FixedPolarOrthogonality.finset_box_sum_option_of_flat hX (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F (t z).1)) (q z) (X z)) (fun z => outputNode z (hSizeF z))
      (fun z => fix z (hSizeF z))
  have hsB : E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q X =
      E.ℛ.evalOrZero (E.weightLevelSet (F' (t none).2)) (q none) (X none) ⊞₂
        E.combinedOutput (fun i => E.weightLevelSet (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) :=
    FixedPolarOrthogonality.finset_box_sum_option_of_flat hX (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F' (t z).2)) (q z) (X z)) (fun z => outputNode z (hSizeRight z))
      (fun z => fix z (hSizeRight z))
  have hGatherLeft2 := FixedPolarOrthogonality.gram_none_finsetBoxSum_some_zero hX (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F (t z).1)) (q z) (X z)) (fun z => outputNode z (hSizeF z)) (fun z => outputNode z (hSizeF z))
    (fun z => fix z (hSizeF z)) (fun z => fix z (hSizeF z))
  have hGatherLeft := FixedPolarOrthogonality.gram_none_finsetBoxSum_some_zero hX (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F (t z).1)) (q z) (X z))
    (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F' (t z).2)) (q z) (X z)) (fun z => outputNode z (hSizeF z)) (fun z => outputNode z (hSizeRight z))
    (fun z => fix z (hSizeF z)) (fun z => fix z (hSizeRight z))
  have hGatherRight := FixedPolarOrthogonality.gram_none_finsetBoxSum_some_zero hX (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F (t z).1)) (q z) (X z)) (fun z => outputNode z (hSizeRight z)) (fun z => outputNode z (hSizeF z))
    (fun z => fix z (hSizeRight z)) (fun z => fix z (hSizeF z))
  have hGatherRight2 := FixedPolarOrthogonality.gram_none_finsetBoxSum_some_zero hX (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F' (t z).2)) (q z) (X z))
    (fun z => E.ℛ.evalOrZero (E.weightLevelSet (F' (t z).2)) (q z) (X z)) (fun z => outputNode z (hSizeRight z)) (fun z => outputNode z (hSizeRight z))
    (fun z => fix z (hSizeRight z)) (fun z => fix z (hSizeRight z))
  have hApplyLeft := h₁ E hEFirst m (fun z => E.weightLevelSet (F (t z).1)) q X hcard hSizeF hX
  have hApplyRight := h₁ E hEFirst m (fun z => E.weightLevelSet (F' (t z).2)) q X hcard hSizeRight hX
  have hNoneNormSqLe := h₃ E hEMono m (q none) (E.weightLevelSet (F (t none).1)) (X none) (hSizeF none) (hU none)
  have hNormLeft := h₂ E hESecond m (fun z => E.weightLevelSet (F (t z).1)) q X hcard hSizeF hU
  have hNormRight := h₂ E hESecond m (fun z => E.weightLevelSet (F' (t z).2)) q X hcard hSizeRight hU
  have hab := RealizationSystem.gram_gather_gather_lower_bound E.ℛ (by omega : 1 ≤ E.depth6) (hSizeImp (hSizeF none)) (hSizeImp (hSizeRight none)) (hadm none)
    (hadm none) (hU none) (hU none)
  rw [hsA] at hNormLeft
  rw [hsB] at hNormRight
  unfold ZeroDensityData2.gramPairing
  beta_reduce
  rw [hsA, hsB]
  set a := E.ℛ.evalOrZero (E.weightLevelSet (F (t none).1)) (q none) (X none) with ha
  set b := E.ℛ.evalOrZero (E.weightLevelSet (F' (t none).2)) (q none) (X none) with hb
  set Y := E.combinedOutput (fun i => E.weightLevelSet (F (t (some i)).1)) (fun i => q (some i)) (fun i => X (some i)) with hY
  set V := E.combinedOutput (fun i => E.weightLevelSet (F' (t (some i)).2)) (fun i => q (some i)) (fun i => X (some i)) with hV
  have hGramAY : pairing2 a Y = 0 := hGatherLeft2
  have hGramAV : pairing2 a V = 0 := hGatherLeft
  have hbY : pairing2 b Y = 0 := hGatherRight
  have hbV : pairing2 b V = 0 := hGatherRight2
  set u := (E.Z ^ (k + κ + 3))⁻¹ with hu
  have hDataZ : 100 ≤ E.Z := E.hundred_le
  have hu0 : 0 ≤ u := by positivity
  have hu2 : (E.Z ^ (2 * (k + κ + 3)))⁻¹ = u ^ 2 := by rw [hu, pow_mul', inv_pow]
  have hGramDecAY : pairing2 (E.S.reduce2 a) (E.S.reduce2 Y) ≤ u ^ 2 := hu2 ▸ hApplyLeft
  have hGramDecBV : pairing2 (E.S.reduce2 b) (E.S.reduce2 V) ≤ u ^ 2 := hu2 ▸ hApplyRight
  have dA : dist (E.S.reduce2 (a ⊞₂ Y)) (E.S.reduce2 a ⊞₂ E.S.reduce2 Y) ≤ 2 * u := by
    apply dist_le_of_sq_le_sq (by positivity)
    have := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S a Y
    rw [hGramAY] at this
    nlinarith
  have hDistAddLe : dist (E.S.reduce2 (b ⊞₂ V)) (E.S.reduce2 b ⊞₂ E.S.reduce2 V) ≤ 2 * u := by
    apply dist_le_of_sq_le_sq (by positivity)
    have := ImportedHeightTransferSite.ReductionIndependence.dist_sq_reduce_box_le_gram_gap E.S b V
    rw [hbV] at this
    nlinarith
  have hab' : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 a b := hab
  have hNormSqLe : norm2 a ^ 2 ≤ E.Z ^ 2 := hNoneNormSqLe
  have hNormA : norm2 (E.S.reduce2 a) ≤ E.Z := by
    rw [ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S a]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).1 hNormSqLe
  have hNormAY : norm2 (E.S.reduce2 (a ⊞₂ Y)) ≤ E.Z ^ (κ + 1) := by rw [ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]; exact hNormLeft
  have hNormBV : norm2 (E.S.reduce2 (b ⊞₂ V)) ≤ E.Z ^ (κ + 1) := by rw [ImportedHeightTransferSite.ReductionIndependence.norm_from_zero_restrict E.S]; exact hNormRight
  set levelA := E.S.reduce2 a with hrAux3
  set channelSide := E.S.reduce2 b with computable_bound_principle
  set decompY := E.S.reduce2 Y with hrBound6
  set decompV := E.S.reduce2 V with hCRel
  set decompAY := E.S.reduce2 (a ⊞₂ Y) with hRA
  set decompBV := E.S.reduce2 (b ⊞₂ V) with hRRestrict
  have hNormSum3 : norm2 (levelA ⊞₂ decompY) ≤ E.Z ^ (κ + 1) + 2 * u := by
    have h1 : dist (levelA ⊞₂ decompY) 0 ≤ dist (levelA ⊞₂ decompY) decompAY + dist decompAY 0 := dist_triangle _ _ _
    have h2 : dist (levelA ⊞₂ decompY) decompAY ≤ 2 * u := by rw [dist_comm]; exact dA
    have h3 : dist decompAY 0 ≤ E.Z ^ (κ + 1) := hNormAY
    show dist (levelA ⊞₂ decompY) 0 ≤ _
    linarith
  have hGramSuperadd : pairing2 levelA (channelSide ⊞₂ decompV) + pairing2 decompY (channelSide ⊞₂ decompV) ≤ pairing2 (levelA ⊞₂ decompY) (channelSide ⊞₂ decompV) := by
    have := MetricCone.inner_box_left_of_compatible (channelSide ⊞₂ decompV) levelA decompY
    rwa [MetricCone.inner_comm (channelSide ⊞₂ decompV) levelA, MetricCone.inner_comm (channelSide ⊞₂ decompV) decompY, MetricCone.inner_comm (channelSide ⊞₂ decompV)] at this
  have hConeAux := MetricCone.inner_box_left_of_compatible decompY channelSide decompV
  have hGramNonneg : 0 ≤ pairing2 decompY channelSide := by
    have := gram_le_gram_proj E Y b
    rwa [MetricCone.inner_comm Y b, hbY] at this
  have hInnerSubA := MetricCone.inner_sub_le_norm_mul_dist levelA decompBV (channelSide ⊞₂ decompV)
  have hGramABLe : pairing2 a b ≤ pairing2 levelA decompBV := by
    have h1 := gram_le_gram_proj E a (b ⊞₂ V)
    have h2 := MetricCone.inner_box_left_of_compatible a b V
    rw [hGramAV] at h2
    linarith
  have hInnerSubB := MetricCone.inner_sub_le_norm_mul_dist decompBV (levelA ⊞₂ decompY) decompAY
  rw [MetricCone.inner_comm decompBV (levelA ⊞₂ decompY), MetricCone.inner_comm decompBV decompAY] at hInnerSubB
  have hInnerSubSum := MetricCone.inner_sub_le_norm_mul_dist (levelA ⊞₂ decompY) (channelSide ⊞₂ decompV) decompBV
  have e1 : norm2 levelA * dist decompBV (channelSide ⊞₂ decompV) ≤ E.Z * (2 * u) :=
    mul_le_mul hNormA hDistAddLe dist_nonneg (by linarith)
  have e2 : norm2 decompBV * dist (levelA ⊞₂ decompY) decompAY ≤ E.Z ^ (κ + 1) * (2 * u) :=
    mul_le_mul hNormBV (by rw [dist_comm]; exact dA) dist_nonneg (by positivity)
  have hProdLe : norm2 (levelA ⊞₂ decompY) * dist (channelSide ⊞₂ decompV) decompBV ≤ (E.Z ^ (κ + 1) + 2 * u) * (2 * u) :=
    mul_le_mul hNormSum3 (by rw [dist_comm]; exact hDistAddLe) dist_nonneg (by positivity)
  have hETSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := by
    obtain ⟨⟨⟨he, -⟩, -⟩, -⟩ := E.width_params_exist
    have hOneLeT : 1 ≤ E.sc.T := by linarith [E.sc.hundred_le_T]
    have hTPos : 0 < E.sc.T := by linarith
    have hZLeT : E.Z ≤ E.sc.T :=
      (le_self_pow₀ (by linarith) (by omega : c₁ + c₂ + c₃ + k + 4 ≠ 0)).trans hZT
    have hTPowLe : E.sc.T ^ (k + 2) * E.sc.T ^ 2 ≤ E.sc.T ^ E.depth6 := by
      rw [← pow_add]; exact pow_le_pow_right₀ hOneLeT (by omega)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right he (by positivity)
      _ ≤ (E.sc.T ^ (k + 2) * E.sc.T ^ 2)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hTPowLe) (by positivity)
      _ = (E.sc.T ^ (k + 2))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + 2))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) hZLeT _)
  have hB := error_sum_le_inv_Z_pow κ k hDataZ hu hETSqLeInvZPow
  linarith

end ZetaTheory.ZeroDensityData2.StageChainGram

end
