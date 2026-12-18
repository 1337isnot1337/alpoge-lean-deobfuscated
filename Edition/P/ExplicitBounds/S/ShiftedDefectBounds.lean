/- Reading edition
With numerical, depth-weight, and z bounds, estimates a.adjustedDegree3 z on admissible
data by ±levelLambdaDivPow 2 * J, above for expressions (atomCount ≤ Q) via
near-fixedness and a.top, and below for atoms in three shift cases via Lipschitz bounds.
-/

import P.ExplicitBounds.L.LatticeExpressionDefectBound
import P.ExplicitBounds.I.IndependentApproxLemmas

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithmeticCore
open ArithmeticCore.G (WittCoordinateIndex PairedCoordinateIndex)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem normFromZero_boolIndicator_le_one2 (A : ArithmeticModel) (q : Nat.Primes) (T : A.M.Sub Unit) :
    norm2 (Filtration2.indicator2 T).centerByFirstMoment ≤ 1 := by
  have hm := (A.pl q).mass_eq_one
  refine (Filtration2.norm_centerByFirstMoment_le hm (Filtration2.indicator2 T)).trans ((sq_le_one_iff₀ (normOf_nonneg _)).1 ?_)
  exact (Filtration2.norm_indicator_sq T).trans_le ((Filtration2.val_le_total T).trans_eq hm)

private theorem defect_sub_sqrt_dist_le_of_eq_deg {A : ArithmeticModel} (d : DegreeTheory A) {q : Nat.Primes} {p : A.X q}
    (hp : (A.pl q).relativeVolume p = 0) {T T' : A.M.Sub Unit} (hDegEq : d.deg T' = d.deg T) :
    LocalDegreeBounds.adjustedDegree3 d q p T - Real.log (q : ℕ) * (√(ValuedLattice.dist2 T T') * dist p IntegrableChain.o) ≤
        LocalDegreeBounds.adjustedDegree3 d q p T' := by
  have hb := mul_le_mul_of_nonneg_left (abs_le.1 ((LocalDegreeBounds.local_degree_estimates.lipschitz A d q p p hp
      hp).2.2.1 T T')).2
    (Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le))
  rw [mul_sub] at hb
  simp only [LocalDegreeBounds.adjustedDegree3, hDegEq]
  linarith

private theorem log_prime_mul_sqrt_delta_le {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}
    (h : K.ScaleInequalities) {q : Nat.Primes} {δ r : ℝ} (hδ : δ ≤ 1 / (K.Q : ℝ) ^ 30) (hr0 : 0 ≤ r)
    (hr : Real.log (q : ℕ) * r ≤ (K.Q : ℝ) ^ 8 * K.lambdaScale * K.J) :
    Real.log (q : ℕ) * (√δ * r) ≤ K.levelLambdaDivPow 7 * K.J := by
  have hs : √δ ≤ 1 / (K.Q : ℝ) ^ 15 := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rwa [div_pow, one_pow, ← pow_mul]
  have hLogNonneg : 0 ≤ Real.log (q : ℕ) := Real.log_nonneg (Nat.one_le_cast.mpr q.2.one_lt.le)
  have hQ := (h.q_pow_pos 7).ne'
  calc Real.log (q : ℕ) * (√δ * r) = √δ * (Real.log (q : ℕ) * r) := by ring
    _ ≤ 1 / (K.Q : ℝ) ^ 15 * ((K.Q : ℝ) ^ 8 * K.lambdaScale * K.J) :=
        mul_le_mul hs hr (mul_nonneg hLogNonneg hr0) (by positivity)
    _ = K.levelLambdaDivPow 7 * K.J := by
        rw [K.scaled_lambda_eq_div_pow, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 8 * (K.Q :     ℝ) ^ 7 by ring]
        field_simp

private theorem dist_le_inv_pow_of_same_target {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
    {a : PrimeFrame K dep τ} (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) {T T' : A.M.Sub Unit}
    {U : ResidueSubobjectFamily A n (PairedCoordinateIndex dep)} (hT : a.approximatesResidues T U (1 / (K.Q : ℝ) ^ 32) 3)
    (hT' : a.approximatesResidues T' U (1 / (K.Q : ℝ) ^ 32) 3) : ValuedLattice.dist2 T T' ≤ 1 / (K.Q : ℝ) ^ 30 := by
  have hc : 3 + 3 ≤ K.Q ^ 9 := by
    have := h.hundred_mul_q_pow_le_nat (i := 0) (j := 9) (by norm_num)
    rw [pow_zero, mul_one] at this
    omega
  have hPowLe : 1 / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 :=
    one_div_le_one_div_of_le (h.q_pow_pos 32) (h.q_pow_mono (by norm_num))
  have hBound := h.hundred_mul_div_q_pow_le zero_le_one (i := 30) (j := 32) (by norm_num)
  have hpos : 0 ≤ 1 / (K.Q : ℝ) ^ 32 := by positivity
  linarith [hT.dist_le_of_common_approximation h hs hT' hc]

namespace PrimeFrame.StageRepresentatives
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeFrame K dep τ}
  (V : a.StageRepresentatives)

theorem shifted_defect_eval_le (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ) (z : ι → ℤ)
    (x : LatticeExpression (G.StageDatum dep (ι → ℤ))) (hz : a.IsBounded2 z) (hx : x.everyAtom a.admissibleStage)
    (hw : atomCount x ≤ K.Q) : a.adjustedDegree3 z (x.eval V.stageSubobject) ≤ K.levelLambdaDivPow 2 * K.J := by
  obtain ⟨hFirst, hDegBound, hThird⟩ := V.eval_stage_generated_and_bounds h hs x hx hw
  set T := x.eval V.stageSubobject
  set g := a.move z
  set y : A.M.F := ((1 : ℕ) : ℝ≥0) • Filtration2.indicator2 T
  have hy : K.testFiltration y := (ScaleParameters.test_indicator_and_box_sum h 1 hFirst hDegBound h.one_le_rho
    ((ScaleParameters.bounded_zero2 h).mono h zero_le_one)).1
  have hNear : Symmetrization.NearFixedOfApprox K.level a.frame (g⁻¹ • y) (1 / (K.Q : ℝ) ^ 15) (10 * K.π)
      ((K.Q : ℝ) ^ 10 * K.μ) := by
    refine approx_inv_action_of_shift_close K.level a.hCoordFamily.1 (a.move_agreeOff_digit_image z hz) ?_
    refine Symmetrization.near_fixed_mono height_prime_laws_hold K.level a.frame y _ _ _ _ _ _ (hThird 1)
      (by norm_num) (by linarith [h.pi_lower_bounds.1]) ?_
    exact mul_le_mul_of_nonneg_right (h.q_pow_mono (by norm_num)) h.mu_nonneg
  have htop := a.top _ _ (hy.smul h g⁻¹) (by positivity) hNear
  have hΛ : (A.pl a.q).relativeVolume (g • a.Λ) = 0 := (A.height_smul_origin_fixed a.q g a.Λ).1.trans a.volume3
  have hActionPairing := (LocalDegreeBounds.local_degree_estimates.action_property A d a.q g a.Λ).2.2.1 _ (hy.smul h g⁻¹).1
  rw [show A.toEquivariantModel.actOn g (g⁻¹ • y) = y from smul_inv_smul g y,
    (LocalDegreeBounds.local_degree_estimates.boxSum A d a.q _ hΛ).1] at hActionPairing
  have hn : norm2 (g⁻¹ • y).centerByFirstMoment ≤ 1 := by
    rw [ScaleParameters.centered_norm_rename g⁻¹ hy.1, Filtration2.centerByFirstMoment_smul, normOf_smul]
    simpa using normFromZero_boolIndicator_le_one2 A a.q T
  have hJPos := h.j_pos
  have e₁ : K.levelLambdaDivPow 10 * K.J * norm2 (g⁻¹ • y).centerByFirstMoment ≤ K.levelLambdaDivPow 10 * K.J :=
    mul_le_of_le_one_right (mul_pos (h.scaled_lambda_pos 10) hJPos).le hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lambdaScale * K.J * (1 / (K.Q : ℝ) ^ 15) = K.levelLambdaDivPow 4 * K.J := by
    have := (h.q_pow_pos 4).ne'
    rw [K.scaled_lambda_eq_div_pow, show (K.Q : ℝ) ^ 15 = (K.Q : ℝ) ^ 11 * (K.Q : ℝ) ^ 4 by ring]
    field_simp
  have e₃ : K.levelLambdaDivPow 10 + K.levelLambdaDivPow 4 + K.levelLambdaDivPow 40 ≤ K.levelLambdaDivPow 2 := by
    linarith [h.scaled_lambda_antitone (i := 4) (j := 10) (by norm_num),
      h.scaled_lambda_antitone (i := 4) (j := 40) (by norm_num),
      h.hundred_mul_scaled_lambda_le (i := 2) (j := 4) (by norm_num), h.scaled_lambda_pos 4]
  have e₄ := mul_le_mul_of_nonneg_right e₃ hJPos.le
  simp only [Nat.cast_one, NNReal.coe_one, one_mul] at hActionPairing
  change LocalDegreeBounds.adjustedDegree3 d a.q (g • a.Λ) T ≤ _
  linarith

theorem neg_err_le_shifted_defect_atom (h : K.ScaleInequalities) (hs : DepthWeightBounds K dep τ)
    (z : ι → ℤ) (x : G.StageDatum dep (ι → ℤ)) (hz : a.IsBounded2 z) (hx : a.admissibleStage x)
    (hCases : x.y = z ∨ (x.y = 0 ∧ x.s ≤ x.t) ∨ (z = 0 ∧ isSmallPrimeMultiple K a.q a.exponent2 x.y)) :
    -(K.levelLambdaDivPow 2 * K.J) ≤ a.adjustedDegree3 z (V.stageSubobject x) := by
  obtain ⟨hxa, hW⟩ := hx
  set T₀ := (V.rep x.s x.t).step (V.level x.s x.t x.β)
  have hLower : -(K.levelLambdaDivPow 4 * K.J) ≤ LocalDegreeBounds.adjustedDegree3 d a.q a.Λ T₀ := V.lowerBound3 _ _ _
      hW.1
  have hValidZero : a.IsBounded2 0 := fun l => by
    rw [Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  have hMoveZero : ∀ T, LocalDegreeBounds.renameSubobject A (a.move 0) T = T := fun T => by
    rw [a.move_zero]
    exact A.act.one Unit T
  have hAux := V.step_approx_and_zero_shift h hs
  have hTBound := hAux (a.move 0) 0 x.s x.t (V.level x.s x.t x.β) hW (a.move_agreeOff_digit_image 0 hValidZero)
  simp only [hMoveZero] at hTBound
  have hinv : ∀ g : finiteRenamingGroup, LocalDegreeBounds.adjustedDegree3 d a.q (g • a.Λ) (LocalDegreeBounds.renameSubobject A g T₀) =
      LocalDegreeBounds.adjustedDegree3 d a.q a.Λ T₀ :=
    fun g => (LocalDegreeBounds.local_degree_estimates.action_property A d a.q g a.Λ).2.1 T₀ hTBound.1.1
  have hDegAct : ∀ g : finiteRenamingGroup, d.deg (LocalDegreeBounds.renameSubobject A g T₀) = d.deg T₀ :=
      fun g => d.act g T₀ hTBound.1.1
  have hJPos := h.j_pos
  have hsum : K.levelLambdaDivPow 4 + K.levelLambdaDivPow 7 + K.levelLambdaDivPow 10 ≤ K.levelLambdaDivPow 2 := by
    linarith [h.scaled_lambda_antitone (i := 4) (j := 7) (by norm_num),
      h.scaled_lambda_antitone (i := 4) (j := 10) (by norm_num),
      h.hundred_mul_scaled_lambda_le (i := 2) (j := 4) (by norm_num), h.scaled_lambda_pos 4]
  have hMulLe := mul_le_mul_of_nonneg_right hsum hJPos.le
  have h7 := mul_pos (h.scaled_lambda_pos 7) hJPos
  have hTenPos := mul_pos (h.scaled_lambda_pos 10) hJPos
  change -(K.levelLambdaDivPow 2 * K.J) ≤ LocalDegreeBounds.adjustedDegree3 d a.q (a.move z • a.Λ)
      (LocalDegreeBounds.renameSubobject A (a.move x.y) T₀)
  rcases hCases with hy | ⟨hy, hst⟩ | ⟨hzZero, hSmall12⟩
  · rw [hy, hinv]
    linarith
  · rw [hy, hMoveZero]
    have hd := dist_le_inv_pow_of_same_target h hs ((hAux (a.move z) z x.s x.t (V.level x.s x.t x.β) hW
      (a.move_agreeOff_digit_image z hz)).2 hst) (hTBound.2 hst)
    have hc := defect_sub_sqrt_dist_le_of_eq_deg d ((A.height_smul_origin_fixed a.q (a.move z) a.Λ).1.trans a.volume3)
      (hDegAct (a.move z)).symm
    rw [hinv] at hc
    have hdist : dist (a.move z • a.Λ) IntegrableChain.o = dist a.Λ IntegrableChain.o := by
      calc dist (a.move z • a.Λ) IntegrableChain.o
          = dist (a.move z • a.Λ) (a.move z • (IntegrableChain.o : A.X a.q)) := by
            rw [(A.height_smul_origin_fixed a.q (a.move z) IntegrableChain.o).2]
        _ = dist a.Λ IntegrableChain.o := dist_smul _ _ _
    have hm := log_prime_mul_sqrt_delta_le h hd (r := dist (a.move z • a.Λ) IntegrableChain.o) dist_nonneg
      (by rw [hdist]; exact a.distBound2)
    linarith
  · rw [hzZero, a.move_zero, one_smul]
    obtain ⟨g, hSmall2, hoff⟩ := a.small x.y hSmall12
    have hd := dist_le_inv_pow_of_same_target h hs (hAux g x.y x.s x.t (V.level x.s x.t x.β) hW hoff).1
      (hAux (a.move x.y) x.y x.s x.t (V.level x.s x.t x.β) hW (a.move_agreeOff_digit_image x.y hxa)).1
    have hc := defect_sub_sqrt_dist_le_of_eq_deg d a.volume3 ((hDegAct (a.move x.y)).trans (hDegAct g).symm)
    have hm := log_prime_mul_sqrt_delta_le h hd (r := dist a.Λ IntegrableChain.o) dist_nonneg a.distBound2
    have hAbsLe := (abs_le.1 ((LocalDegreeBounds.local_degree_estimates.lipschitz A d a.q a.Λ (g • a.Λ) a.volume3
      ((A.height_smul_origin_fixed a.q g a.Λ).1.trans a.volume3)).1 (LocalDegreeBounds.renameSubobject A g T₀))).1
    rw [hinv, dist_comm] at hAbsLe
    linarith

end PrimeFrame.StageRepresentatives

end ArithBounds.PrimeFrameApproximation
