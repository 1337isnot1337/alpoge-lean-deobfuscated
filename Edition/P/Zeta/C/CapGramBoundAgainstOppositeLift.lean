/- Reading edition
Computes total profile mass and bounds the squared norm of the top filtration to obtain a
Gram lower bound against the constant lift of the opposite filtration.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

private theorem profileMassSum_eq_scaled_moments : profileMassSum sc.n D.transfer16.b = D.transfer16.betaScale2 * (D.baseAndLeftWeightMass + D.hDigitSumMem) := by
  have hActivityPos : 0 ≤ D.transfer16.betaScale2 := le_trans g.betaPos.le D.transfer16.betaLower
  have hs : ∀ i, totalWeight5 sc.n (D.transfer16.b i) = D.transfer16.betaScale2 * totalWeight5 sc.n (D.transfer16.a i) := by
    intro i
    simp only [totalWeight5, ProfilePerturbationData.b, NNReal.coe_mul, Real.coe_toNNReal _ hActivityPos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext μ
    ring
  simp only [profileMassSum, hs, ← Finset.mul_sum]
  congr 1
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type]
  simp only [baseAndLeftWeightMass, baseWeightMass, hDigitSumMem, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit]
  ring

private theorem top_normSq_le_three_mul_T (B : SignedDigitExpansion) (hB : B.Is fun o => (D.transfer16.X o, D.transfer16.T₀ o, D.Y o)) :
    norm2 (B.top w.W) ^ 2 ≤ 3 * sc.T := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTop : B.top w.W = partitionValue w.W (fun o => (D.transfer16.X o, D.transfer16.T₀ o, D.Y o)) := by
    rw [partitionValue, hB]
    rfl
  rw [hTop, normFromZero_partitionElement_sq hB.compare_of_coordinate_dependence]
  refine (ZeroEstimates.entropy_le_log_card hB.compare_of_coordinate_dependence).trans ?_
  rw [Fintype.card_prod, Fintype.card_prod, w.card_copy_sum, w.card_copy_sum]
  rcases Nat.eq_zero_or_pos (Fintype.card bound12) with h0 | h0
  · rw [h0]
    simp only [zero_mul, mul_zero, Nat.cast_zero, Real.log_zero]
    linarith
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hQ : (0 : ℝ) < AlgNumbers (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hΘ : (0 : ℝ) < Fintype.card bound12 := by exact_mod_cast h0
    push_cast
    rw [Real.log_mul (pow_pos hN _).ne' (mul_pos hΘ (pow_pos hQ _)).ne',
      Real.log_mul hΘ.ne' (pow_pos hQ _).ne', Real.log_pow, Real.log_pow]
    have h1 := D.transfer16.cardBounds.2
    have h2 := (D.transfer16.qBounds (.inr ())).2
    have h3 : Real.log (Fintype.card bound12) ≤ sc.T := by
      rw [Real.log_le_iff_le_exp hΘ]
      exact D.transfer16.firstBound
    linarith

variable {D}

theorem gram_constant_lift_neg_lower_bound (B : SignedDigitExpansion) (hB : B.Is fun o => (D.transfer16.X o, D.transfer16.T₀ o, D.Y o)) :
    -(D.baseAndLeftWeightMass + D.hDigitSumMem) - D.o / (g.β * sc.T ^ 2) ≤
      pairing2 D.projectiveFiltration (ProjectiveFiltration.constantLift (primeFrobeniusData p.1.P) (S.reduce2 (B.neg2 w.W))) := by
  have hβ := g.betaPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hA : g.β ≤ D.transfer16.betaScale2 := D.transfer16.betaLower
  have hActivityPos : 0 < D.transfer16.betaScale2 := lt_of_lt_of_le hβ hA
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by
    rw [D.cur.hk]
    exact Nat.le_ceil _
  have hTPowSixtyPos : 0 < sc.T ^ 60 := by positivity
  have hCurKPos : 0 < (D.cur.k : ℝ) := lt_of_lt_of_le hTPowSixtyPos hk
  have hneg := D.cur.neg B (top_normSq_le_three_mul_T D B hB)
  have hip := S.res.sum_gram_div_le_gram_constantLift D.cur.D D.cur.k D.transfer16.betaScale2.toNNReal (B.neg2 w.W)
  rw [Real.coe_toNNReal _ hActivityPos.le] at hip
  refine le_trans ?_ hip
  rw [le_div_iff₀ (mul_pos hCurKPos hActivityPos)]
  refine le_trans ?_ hneg
  rw [profileMassSum_eq_scaled_moments D]
  have hCurErrLe : D.cur.err ≤ D.o * (D.cur.k * D.transfer16.betaScale2) := by
    have e1 : D.o = 20 * g.β / sc.T ^ 20 := by
      simp only [o, zpow_neg, zpow_ofNat]
      ring
    rw [e1]
    have e2 : 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) = 20 * g.β ^ 2 * sc.T ^ 40 := by
      field_simp
    have hPowThirtyLeForty : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hb2 : 0 < g.β ^ 2 := by positivity
    calc D.cur.err ≤ g.β ^ 2 * sc.T ^ 30 := D.cur.graded_piece_map_le
      _ ≤ 20 * g.β ^ 2 * sc.T ^ 40 := by
        have h5 := mul_le_mul_of_nonneg_left hPowThirtyLeForty hb2.le
        have hBetaTermNonneg : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
        linarith
      _ = 20 * g.β / sc.T ^ 20 * (sc.T ^ 60 * g.β) := e2.symm
      _ ≤ 20 * g.β / sc.T ^ 20 * (D.cur.k * D.transfer16.betaScale2) := by gcongr
  have hBetaTSqPos : 0 < g.β * sc.T ^ 2 := by positivity
  have h4 : D.cur.err / (g.β * sc.T ^ 2) ≤ D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.transfer16.betaScale2) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hCurErrLe hBetaTSqPos.le
  have hScaledDiffEq : (-(D.baseAndLeftWeightMass + D.hDigitSumMem) - D.o / (g.β * sc.T ^ 2)) * (D.cur.k * D.transfer16.betaScale2) =
      -(D.cur.k * (D.transfer16.betaScale2 * (D.baseAndLeftWeightMass + D.hDigitSumMem))) - D.o / (g.β * sc.T ^ 2) * (D.cur.k * D.transfer16.betaScale2) := by
    ring
  rw [hScaledDiffEq]
  linarith

end SphereCapData

end ZetaTheory.SmallDigitFold
