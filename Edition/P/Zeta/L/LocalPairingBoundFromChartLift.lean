/- Reading edition
Uses a determinant-one lift of a chart matrix, a truncated pairing estimate and an order
bound to derive a local pairing lower bound.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.ZeroEstimates.I.IntegratedDefectProperties
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SmallDigitFold.ChartLiftPairing

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem log_one_add_le_sq_of_le_pow3 {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ hOneLeT5
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTPos
  push_cast at h3
  nlinarith

theorem mul_sub_error_le_local_pairing (x : OnePoint (algClosureZMod p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = chartMatrix x) {Γ : Type} (Z : SampleDomain → Γ) (hDataZ : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : IsIntegerStep y (betaScaleIndex sc g)) (hdy : dist y (D.lo.toNNReal • partitionValue w.W Z) ≤ 3)
    (hPairingLower2 : D.cur.k * (D.lo * D.transfer16.betaScale2 * m) - 2 * D.cur.err ≤
      D.cur.D.supportFiltration.truncatedLocalPairing (toF g₀) y (betaScaleIndex sc g))
    (hOr : S.res.filtrationDefect D.cur.D.supportFiltration x (2 * betaScaleIndex sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ ProjectiveFiltration.localPairing x (t • D.stepFiber Z) D.projectiveFiltration := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hThousandLeC2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta : 1 ≤ g.β := by
    obtain ⟨-, -, hPowLeBeta, -⟩ := D.width_params_exist.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowLeBeta
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaLeActivity : g.β ≤ D.transfer16.betaScale2 := D.transfer16.betaLower
  have hActivityPos : 0 < D.transfer16.betaScale2 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta.trans D.lamLower
  have hLoPos : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.stepFiber Z) (S.res.restrictValue y) ≤ 3 := by
    have hF : D.stepFiber Z = S.res.restrictValue (partitionValue w.W Z) := rfl
    rw [hF, ← ReductionData6.reduce_smul]
    exact (S.res.reduceFiltration_dist_le _ _).trans (by rw [dist_comm]; exact hdy)
  have hFiltrationEstimate := ReductionData6.le_localPairing_scaledReduction (Z := S.res) D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal hg₀ hgx hy hw
    (le_refl (2 * betaScaleIndex sc g)) hOr
  have hSixNormLeTwiceErr : 6 * norm2 (S.res.projectiveReduction D.cur.D.supportFiltration) ≤ 2 * D.cur.err := by
    rw [S.res.normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.hTripleNormLeErr]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.transfer16.betaScale2 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hActivityPos
  have hErrLe : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
    have hInvTPowMul : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have hBetaNonneg2 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hInvTPowMul]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [SphereCapData.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
    have h3 := D.cur.graded_piece_map_le
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have hBetaTermNonneg : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have hActivityCoe : ((D.transfer16.betaScale2.toNNReal : ℝ≥0) : ℝ) = D.transfer16.betaScale2 := Real.coe_toNNReal _ hActivityPos.le
  have hLoCoe : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoPos.le
  have hPairingLower : D.lo * m - D.o ≤ ProjectiveFiltration.localPairing x (D.lo.toNNReal • D.stepFiber Z) D.projectiveFiltration := by
    refine le_trans ?_ hFiltrationEstimate
    rw [hActivityCoe, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.transfer16.betaScale2) = D.cur.k * (D.lo * D.transfer16.betaScale2 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with hLoPrimeDef
  have hLoPrimePos : 0 < lo' := by rw [← NNReal.coe_pos, hLoCoe]; exact hLoPos
  set s : ℝ≥0 := t / lo' with hsDef
  have hs1 : s ≤ 1 := by
    rw [hsDef, div_le_one hLoPrimePos, ← NNReal.coe_le_coe, hLoCoe]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoPrimePos.ne'
  have hcc := LocalModels.ProjectiveFiltration.local_pairing_concave D.projectiveFiltration x 0 (lo' • D.stepFiber Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [MetricCone.MetricCone2.geodesic_zero_left _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hLoCoe, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hCastSLeOne : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [SphereCapData.o]; have := g.betaPos; positivity
  have hm := mul_le_mul_of_nonneg_left hPairingLower hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have hSMulLe : s * D.o ≤ D.o := mul_le_of_le_one_left hE hCastSLeOne
  have hConvexEq : (1 - (s : ℝ)) * 0 + s * ProjectiveFiltration.localPairing x (lo' • D.stepFiber Z) D.projectiveFiltration = s * ProjectiveFiltration.localPairing x (lo' • D.stepFiber Z) D.projectiveFiltration := by ring
  rw [hConvexEq] at hcc
  linarith

end ZetaTheory.SmallDigitFold.ChartLiftPairing
