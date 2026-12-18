/- Reading edition
Proves an upper bound for shifted pairing sums over large primes past explicit
thresholds, under band approximant and independent site hypotheses, and proves that
log q minus depth and scale terms is at most the r′ multiple of log Q. One name
misleads: exists_integral_lower_bound is the upper bound, and its integral term sits in
the bounding expression.
-/

module

public import P.Zeta.T.ThetaConjugationSetupBound
public import P.Zeta.S.SetupWeightAndMassIdentities
public import P.Zeta.A.AsymptoticPrimeSumAndHeightBounds
public import P.Zeta.C.CrossFieldPropertiesStatement
public import P.Zeta.A.AsymptoticWeightedNormEstimate
public import P.Zeta.S.SetupPairingLowerBound
public import P.Zeta.S.SupportSplitPairingBounds
public import P.Zeta.J.JointOutputGramBound

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem RefinedSetup.exists_integral_lower_bound (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) (hR : ExistsIndependentSites L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily bound5 upperExponent), x₀ ≤ Support2.x →
      ∑ p ∈ R.attachedLargePrimeSupport, Support2.w.logPrimeWeight p.1 * ∑ b, (R.L' p).weightedShiftCorrelation (R.flatCount p.1 p.2 b) ≤
        Support2.D - R.r' * Real.log Q * Support2.a₀ * ∑ b, dampedMass (Real.log Support2.x) (Support2.stepFiber b) +
          Real.log Q / 2 * Support2.a₀ * (∑ ν : Fin Support2.N, ∑ τ,
            ∫ u in (0 : ℝ)..Real.log Support2.x, R.S (.inl ν) τ u ^ 2 * Real.exp (-u)) +
          Support2.I * Support2.a₀ / (3 * Real.sqrt Support2.x) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c1, hW⟩ := RefinedSetup.cmFieldPropertiesProof hH β₀ A a K₀ Q cH
  obtain ⟨c2, hG⟩ := RefinedSetup.hLocalSum hH β₀ A a K₀ Q cH
  obtain ⟨cBound, hC⟩ := RefinedSetup.eventually_step_bound hH β₀ A a K₀ Q cH
  obtain ⟨fBound, hF⟩ := RefinedSetup.uniform_bound_of_band_approximant hH β₀ A a K₀ Q cH
  obtain ⟨nBound, hN⟩ := RefinedSetup.outputs_firstMoment_zero_and_norm_bounds (L := L) β₀ A a K₀ Q cH
  obtain ⟨hPowerLower2, hP⟩ := RefinedSetup.eventually_weighted_norm_sum_le (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max (max c1 c2) (max cBound fBound)) (max (max nBound hPowerLower2) 1), fun bound5 hBoundLower windowProfileFamily upperExponent c B => ?_⟩
  simp only [max_le_iff] at hBoundLower
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, hPBoundLower⟩, h7⟩ := hBoundLower
  obtain ⟨x1, hx1⟩ := hW bound5 h1 windowProfileFamily upperExponent c B
  obtain ⟨xG, hx2⟩ := hG bound5 h2 windowProfileFamily upperExponent c B
  obtain ⟨xC, hx3⟩ := hC bound5 h3 windowProfileFamily upperExponent c B
  obtain ⟨xF, hxF⟩ := hF bound5 h4 windowProfileFamily upperExponent c B
  obtain ⟨xN, hOutputBounds⟩ := hN bound5 h5 windowProfileFamily upperExponent c B
  obtain ⟨xP, hxP⟩ := hP bound5 hPBoundLower windowProfileFamily upperExponent c B
  obtain ⟨xPrimeSum, hxPrimeSum⟩ := RefinedSetup.weighted_prime_sum_le_a0_x_sq (L := L) β₀ A a K₀ Q cH windowProfileFamily bound5 upperExponent c B
  obtain ⟨xTransfer, hxTransfer⟩ := RefinedSetup.polylog_Z_term_le_h (L := L) (ImportedHeightTransferSite.exists_theta_conjugation_lower_bound (L := L)).choose β₀ A a K₀ Q cH windowProfileFamily bound5 upperExponent c B
  refine ⟨max (max (max x1 xG) (max xC xF)) (max (max xN xP) (max (max xPrimeSum xTransfer) ((99 + 18 * Real.log Q) ^ 2))),
    fun Support2 R hx => ?_⟩
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hxLower, hiAux⟩, hxCBound, hxBoundA⟩, ⟨hxSecond, hxPBound⟩, ⟨hxRpowLower, hxRpow⟩, hxLast⟩ := hx
  obtain ⟨v, hv, hgEq⟩ := hx2 Support2 R hiAux
  obtain ⟨X, hModularRelationBound, hJAux⟩ := R.exists_nondegenerate_inputs
  obtain ⟨hSign, hgq⟩ := hgEq X hModularRelationBound hJAux
  obtain ⟨hcc, hCcAux⟩ := hx3 Support2 R hxCBound v hv X hModularRelationBound hJAux
  obtain ⟨hm1, hmSecond, hCubeLe, hmFourth, hn1, -⟩ := hOutputBounds Support2 R hxSecond X hModularRelationBound hJAux
  obtain ⟨yp, yA, y2, ⟨hyp, hYpNorm, hYpDist⟩, ⟨hyA, hYANorm, hYAApprox⟩, ⟨hy2, hYTwoNorm, hY2Dist⟩⟩ := hx1 Support2 R hxLower X hModularRelationBound hJAux
  exact ThetaConjugationSetup.setup_bound_of_theta_conjugation Support2 R h7 hxLast (hxTransfer Support2 R hxRpow) (hxPrimeSum Support2 R hxRpowLower) R.sum_logPrimeWeight_suppAtQ_eq_log R.sum_dampedMass_inl_eq_uniformization
    v X hModularRelationBound hSign hgq hcc hCcAux (hxF Support2 R hxBoundA X hModularRelationBound hJAux) hm1 hmSecond hCubeLe (hmFourth v hv) hn1 (hxP Support2 R hxPBound v hv X hModularRelationBound hJAux)
    yp yA y2 hyp hYpNorm hYpDist hyA hYANorm hYAApprox hy2 hYTwoNorm hY2Dist

theorem RefinedSetup.log_q_le_rPrime_log_Q {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily bound5 upperExponent : ℕ}
    (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily bound5 upperExponent) (hlo : 1 ≤ Support2.sc.lo) :
    Real.log Support2.q - Support2.sc.n * Real.log R.q₀ - 3 * Real.log Support2.sc.lo - Real.log Q ≤ R.r' * Real.log Q := by
  have hQ : (0 : ℝ) < Q := by exact_mod_cast R.hQPrime.pos
  have hq₀ : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hLoPos : (0 : ℝ) < Support2.sc.lo := by linarith
  have hq : (0 : ℝ) < Support2.q := by
    haveI := Support2.qNeZero
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h1 := Real.log_le_log hq R.hqUpper.le
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at h1
  push_cast at h1
  nlinarith [h1]

end ZetaTheory
