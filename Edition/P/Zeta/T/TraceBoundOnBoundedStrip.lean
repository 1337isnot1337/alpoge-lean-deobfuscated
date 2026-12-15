/- Reading edition
Bounds the pairing of even parts of selected retractions for disjointly supported elements
in a bounded strip by a constant plus a term linear in the strip width.
-/

module

public import P.Zeta.L.LocalIndependenceSetupData
public import P.Zeta.R.ReducedIndicatorPairingBounds
public import P.Zeta.G.GramBoundFromCenteredIndicators
public import P.Zeta.N.NearestBoundedFiltrationTruncation
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.Zeta.D.DisjointCopyAveragingConstruction
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationHeightAndDiscretization

@[expose] public section

noncomputable section

namespace ZetaTheory.ScalarExtensionEquiv

open AuxiliaryTheory AuxiliaryTheory.MetricCone AuxiliaryTheory.PrimeCoordinates ZeroEstimates.Field ZetaTheory.ScalarExtensionEquiv.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : LocalExpansionData L} {p : Place2 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace LocalApproximationData

theorem trace_zero_on_real_span (U : LocalApproximationData h p ℓ A ρ o) {γ : ℝ} (hγ : 2 * ρ * (U.e + 2 * U.θ) ≤ γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ centeredPairOrbitNeighborhood h.toExt ℓ o → ∀ z : h.W.M.F, Small2 h.toExt ρ z →
      IsSeparatedSupport h.toExt {y} {z} → ∀ o' : ℝ, 0 ≤ o' → NearBoundedPoint h.toExt ρ o' z →
        pairing2 (U.s.toReductionData7.reduce2 y) (U.s.toReductionData7.reduce2 z) ≤ γ + ρ * o' := by
  intro y u hUMem z hz hap o' ho' hZPrimeExists
  simp only [centeredPairOrbitNeighborhood, Set.mem_setOf_eq] at hUMem
  obtain ⟨-, -, i, g, hIGSpec, -⟩ := hUMem
  obtain ⟨z', hZPrimeMem, hZPrimeDistBound⟩ := hZPrimeExists
  have hρ : 0 ≤ ρ := dist_nonneg.trans hz.2
  obtain ⟨k, I, J, hIJSpec, -, hA, hB⟩ := exists_disjoint_uniform_copy h.toExt hap g⁻¹ U.I₀
  obtain ⟨hSmulYSpec, -⟩ := hA y rfl
  have hSmulZSupportedOnJ : SupportedOn J (k • z) := hB z rfl
  have hnr : ∀ w : h.W.M.F, norm2 (U.s.toReductionData7.reduce2 w) = norm2 w := fun w => (U.s.toReductionData7.res.degree_reduce w).2
  have hip : ∀ a b : h.W.M.F,
      pairing2 (U.s.toReductionData7.reduce2 (k • a)) (U.s.toReductionData7.reduce2 (k • b)) = pairing2 (U.s.toReductionData7.reduce2 a) (U.s.toReductionData7.reduce2 b) := by
    intro a b
    have hn : ∀ w : h.W.M.F, norm2 (U.s.toReductionData7.reduce2 (k • w)) = norm2 (U.s.toReductionData7.reduce2 w) := fun w => by
      rw [hnr, hnr, ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging.norm_from_zero_smul_renaming3]
    unfold pairing2
    rw [hn, hn, U.s.toReductionData7.reduction_smul_renaming, U.s.toReductionData7.reduction_smul_renaming, _root_.dist_smul]
  have hScaledDistLe : dist (k • y) (U.pointPairs i).1 ≤ U.θ := by
    rw [hSmulYSpec]
    have h1 : dist (g⁻¹ • y) (ℓ i).1 = dist y (g • (ℓ i).1) := by
      rw [← _root_.dist_smul g, smul_inv_smul]
    have h2 := (U.controlled_approx_of_same_point i).1
    calc dist (g⁻¹ • y) (U.pointPairs i).1 ≤ dist (g⁻¹ • y) (ℓ i).1 + dist (ℓ i).1 (U.pointPairs i).1 :=
          dist_triangle _ _ _
      _ ≤ U.θ := by rw [h1, dist_comm (ℓ i).1]; linarith
  have hnz : norm2 (k • z) ≤ ρ := by rw [ZetaTheory.ImportedHeightTransferSite.DisjointCopyAveraging.norm_from_zero_smul_renaming3]; exact hz.2
  have hGramSmulYSmulZLe : pairing2 (U.s.toReductionData7.reduce2 (k • y)) (U.s.toReductionData7.reduce2 (k • z)) ≤
      pairing2 (U.s.toReductionData7.reduce2 (U.pointPairs i).1) (U.s.toReductionData7.reduce2 (k • z)) + ρ * U.θ := by
    have h1 := abs_inner_sub_le_norm_mul_dist (U.s.toReductionData7.reduce2 (k • z)) (U.s.toReductionData7.reduce2 (k • y)) (U.s.toReductionData7.reduce2 (U.pointPairs i).1)
    rw [inner_comm (U.s.toReductionData7.reduce2 (k • z)) (U.s.toReductionData7.reduce2 (k • y)),
      inner_comm (U.s.toReductionData7.reduce2 (k • z)) (U.s.toReductionData7.reduce2 (U.pointPairs i).1), hnr] at h1
    have hd := U.s.toReductionData7.res.reduceFiltration_dist_le (k • y) (U.pointPairs i).1
    have h3 : norm2 (k • z) * dist (U.s.toReductionData7.reduce2 (k • y)) (U.s.toReductionData7.reduce2 (U.pointPairs i).1) ≤ ρ * U.θ :=
      mul_le_mul hnz (hd.trans hScaledDistLe) dist_nonneg hρ
    linarith [le_abs_self (pairing2 (U.s.toReductionData7.reduce2 (k • y)) (U.s.toReductionData7.reduce2 (k • z)) -
      pairing2 (U.s.toReductionData7.reduce2 (U.pointPairs i).1) (U.s.toReductionData7.reduce2 (k • z)))]
  have hR' : IsBoundedBy (k • z') ((ρ.toNNReal : ℝ≥0) : ℝ) := by
    rw [Real.coe_toNNReal _ hρ]
    exact ZeroEstimates.Field.Discretization.boundedBy_modularAction h.toExt k hZPrimeMem
  have hDistTruncateLe : dist (k • z) ((k • z).truncate2 ρ.toNNReal) ≤ o' :=
    calc dist (k • z) ((k • z).truncate2 ρ.toNNReal) ≤ dist (k • z) (k • z') := dist_truncate_le_dist_of_bounded _ _ _ hR'
      _ = dist z z' := _root_.dist_smul k z z'
      _ ≤ o' := hZPrimeDistBound
  have hGramFormSmulZLe : pairing2 (U.s.toReductionData7.reduce2 (U.pointPairs i).1) (U.s.toReductionData7.reduce2 (k • z)) ≤
      pairing2 (U.s.toReductionData7.reduce2 (U.pointPairs i).1) (U.s.toReductionData7.reduce2 ((k • z).truncate2 ρ.toNNReal)) + ρ * o' := by
    have h1 := inner_sub_le_norm_mul_dist (U.s.toReductionData7.reduce2 (U.pointPairs i).1) (U.s.toReductionData7.reduce2 (k • z))
      (U.s.toReductionData7.reduce2 ((k • z).truncate2 ρ.toNNReal))
    rw [hnr] at h1
    have hd := U.s.toReductionData7.res.reduceFiltration_dist_le (k • z) ((k • z).truncate2 ρ.toNNReal)
    have h3 : norm2 (U.pointPairs i).1 * dist (U.s.toReductionData7.reduce2 (k • z)) (U.s.toReductionData7.reduce2 ((k • z).truncate2 ρ.toNNReal)) ≤
        ρ * o' := mul_le_mul (U.norm_le i).1 (hd.trans hDistTruncateLe) dist_nonneg hρ
    linarith
  have hFormFirstMomentZero : (U.s.toReductionData7.reduce2 (U.pointPairs i).1).mean2 = 0 := by
    rw [(U.s.toReductionData7.res.degree_reduce _).1]
    exact CenteredIndicatorEstimates.firstMoment_fst_eq_zero U i
  have hTruncateSupported : SupportedOn J ((k • z).truncate2 ρ.toNNReal) := supported_on_truncate hSmulZSupportedOnJ _
  have hGramFormTruncateLe : pairing2 (U.s.toReductionData7.reduce2 (U.pointPairs i).1) (U.s.toReductionData7.reduce2 ((k • z).truncate2 ρ.toNNReal)) ≤
      2 * ρ * U.e := by
    refine CenteredIndicatorEstimates.gram_le_of_centered_indicator_bound hρ ?_ hFormFirstMomentZero fun a => ?_
    · show IsBoundedBy (U.s.toReductionData7.res.restrictValue ((k • z).truncate2 ρ.toNNReal)) ρ
      rw [U.s.toReductionData7.res.reduce_truncate]
      have h1 := isBoundedBy_truncate ρ.toNNReal (U.s.toReductionData7.res.restrictValue (k • z))
      rwa [Real.coe_toNNReal _ hρ] at h1
    · show pairing2 _ (Filtration2.indicator2 ((U.s.toReductionData7.res.restrictValue ((k • z).truncate2 ρ.toNNReal)).step a)).center2 ≤ _
      rw [U.s.toReductionData7.res.step_reduce]
      have h1 := CenteredIndicatorEstimates.gram_centered_reduced_indicator_le U i hIJSpec.symm hTruncateSupported a
      rwa [Filtration2.center2, Filtration2.inner_translate_left, hFormFirstMomentZero, neg_zero, zero_mul, add_zero] at h1
  have hθ : 0 ≤ ρ * U.θ := mul_nonneg hρ U.hThetaPos2.le
  calc pairing2 (U.s.toReductionData7.reduce2 y) (U.s.toReductionData7.reduce2 z) = pairing2 (U.s.toReductionData7.reduce2 (k • y)) (U.s.toReductionData7.reduce2 (k • z)) :=
        (hip y z).symm
    _ ≤ 2 * ρ * U.e + ρ * U.θ + ρ * o' := by linarith
    _ ≤ γ + ρ * o' := by nlinarith

end LocalApproximationData

end ZetaTheory.ScalarExtensionEquiv
