/- Reading edition
Shows that for a separated family under band-approximant and admissible-modulus
hypotheses, replacing a single-site chain profile by the full fixed-site profile in the
Busemann function decreases the value by at most an inverse-power error.
-/

module

public import P.Zeta.C.ChainDecompositionOfDepthFunctions
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.S.SeparatedFamilySiteSplitting
public import P.Zeta.S.SingleAndComplementarySiteGramBound
public import P.Zeta.N.NearOrthogonalSumPairingBound
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.N.NormBoundsForGatheredProfiles

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ChainBusemannBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem busemann_singleSite_le_fixedSite (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → DepthProfile L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : SampleDomain → ResidueVector E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.IsSeparatedFamily f n m F Λ → f a τ i ≠ 0 →
      IsAdmissibleExtension E.w E.sc m q → E.IsAdmissibleModulus3 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → Uniform2 X →
      E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i (f a τ i))) q X)
          (E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F
            (E.frobeniusNormalize (τ, i)))) q X)) ≤
        E.S.b (E.ℛ.evalOrZero (E.weightLevelSet (singleDepth τ i (f a τ i))) q X)
          (E.S.nu2 (E.A • E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) q X)) +
          E.g.β * (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := SiteSplitting.gram_single_compl_site_le hH (2 * k + 6)
  obtain ⟨c₂, h₂⟩ := ZetaTheory.ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨max (max c₁ c₂) (2 * k + 9), fun E hE ι _ _ f n m F Λ q _ X a τ i hI hPairing hAdm hContextValid hUpsilonBound hX => ?_⟩
  have hBoundsFirst : E.withinBounds c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have hBoundsSecond : E.withinBounds c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have hEScaledBound : E.withinBounds (2 * k + 9) := hE.mono (le_max_right _ _)
  obtain ⟨hsplit, hPartition, hFBound, hNormLe, hComm, -⟩ := SiteSplitting.separated_family_site_split E hI hPairing hAdm
  have hBSpecOfAdmissible : ∀ {b : GaloisWeightFamily L}, E.SizeParams m b q → ShiftChainCondition E.w E.sc E.depth6 E.B m b :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  have hcR : 2 * k + 9 ≤ E.depth6 := hEScaledBound.1
  have hOneLeIndex : 1 ≤ E.depth6 := by omega
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : 0 < E.Z := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hOneLeZ (by omega : 2 * k + 9 ≠ 0)).trans hEScaledBound.2.1
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := hOneLeZ.trans hZT
  have hTPos : 0 < E.sc.T := by linarith
  have hEMulTSqLeInvZPow : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (2 * k + 6))⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
    have h1 : (E.sc.T ^ E.depth6)⁻¹ ≤ (E.sc.T ^ (2 * k + 8))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega))
    have h2 : (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 = (E.sc.T ^ (2 * k + 6))⁻¹ := by
      rw [show 2 * k + 8 = (2 * k + 6) + 2 by ring, pow_add]
      field_simp
    have h3 : (E.sc.T ^ (2 * k + 6))⁻¹ ≤ (E.Z ^ (2 * k + 6))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_left₀ hZPos.le hZT _)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (2 * k + 8))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans h1) (by positivity)
      _ = (E.sc.T ^ (2 * k + 6))⁻¹ := h2
      _ ≤ (E.Z ^ (2 * k + 6))⁻¹ := h3
  have hβ : E.Z ^ (2 * k + 6) ≤ E.g.β := by
    have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := E.width_params_exist.1.2.2.2.1
    calc E.Z ^ (2 * k + 6) ≤ E.sc.T ^ (2 * k + 6) := pow_le_pow_left₀ hZPos.le hZT _
      _ ≤ E.sc.T ^ E.depth6 := pow_le_pow_right₀ hOneLeT (by omega)
      _ ≤ E.g.β := hTPowLeBeta
  have hw := (E.ℛ.outputNode X (hBSpecOfAdmissible hComm) hAdm hX).mean2
  have hu := (E.ℛ.outputNode X (hBSpecOfAdmissible hPartition) hAdm hX).mean2
  have hFirstMoment := (E.ℛ.outputNode X (hBSpecOfAdmissible hFBound) hAdm hX).mean2
  have hu' := (E.ℛ.outputNode X (hBSpecOfAdmissible hNormLe) hAdm hX).mean2
  have hGatherNormLeZ : ∀ {b : GaloisWeightFamily L}, E.SizeParams m b q → norm2 (E.ℛ.evalOrZero b q X) ≤ E.Z := by
    intro b hb
    have h := h₂ E hBoundsSecond m q b X hb hX
    have h0 := MetricCone.normOf_nonneg (E.ℛ.evalOrZero b q X)
    nlinarith
  have hFirstEstimate := h₁ E hBoundsFirst f n m F Λ q X a τ i hI hPairing hAdm hContextValid hX
  have huv := ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ hOneLeIndex (hBSpecOfAdmissible hPartition) (hBSpecOfAdmissible hFBound) hAdm hAdm hX hX
  have hwv := ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ hOneLeIndex (hBSpecOfAdmissible hComm) (hBSpecOfAdmissible hFBound) hAdm hAdm hX hX
  have hdist : dist (E.ℛ.evalOrZero (E.weight3 (E.singleSiteProfile (E.chainProfile (sumDepths f) (E.frobeniusNormalize (τ, i))) F
      (E.frobeniusNormalize (τ, i)))) q X ⊞₂ E.ℛ.evalOrZero (E.weight3 (SiteSplitting.complSiteProfile E (E.chainProfile (sumDepths f)) F
        (E.frobeniusNormalize (τ, i)))) q X) (E.ℛ.evalOrZero (E.weight3 (E.fixedSiteProfile (E.chainProfile (sumDepths f)) F)) q X) ≤
        E.sc.e * E.sc.T ^ 2 := by
    have hA' := hBSpecOfAdmissible hNormLe
    rw [hsplit] at hA' ⊢
    rw [dist_comm]
    exact ZetaTheory.RealizationSystem.dist_gather_add_box_le E.ℛ hOneLeIndex (hBSpecOfAdmissible hPartition) (hBSpecOfAdmissible hFBound) hA' hAdm hX
  exact SiteSplitting.pairing_le_of_near_orthogonal_sum E k hw hu hFirstMoment hu' (hGatherNormLeZ hComm) (hGatherNormLeZ hFBound) hFirstEstimate huv hwv hdist hEMulTSqLeInvZPow hβ

end ZetaTheory.ZeroDensityData2.ChainBusemannBounds

end
