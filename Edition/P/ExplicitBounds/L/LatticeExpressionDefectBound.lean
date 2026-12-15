/- Reading edition
Combines fixed-subobject indicator invariance, centered norm triangle estimates, and
parameter error bounds to control the evaluated lattice expression functional by a
centered Gram inner product.
-/

import P.ExplicitBounds.R.ResidueApproximationLatticeBounds
import P.ExplicitBounds.M.ModularShearNondegeneracyAndInvariance
import P.ExplicitBounds.F.FiltrationDefectAndPairBounds
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Filtrations.F.FiltrationGramLayerIntegrals
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationMomentsAndIndicators

open scoped NNReal BigOperators
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)
open AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate (atomCount)

private theorem modularAction_boolIndicator_of_fixed {F' : Type} [Field F'] (B : EquivariantModel F') (g : finiteRenamingGroup)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.modularAction g (Filtration2.indicator2 S) = Filtration2.indicator2 S := by
  refine Filtration2.ext (funext fun c => ?_)
  rw [EquivariantModel.actOn_step, Filtration2.step_indicator]
  split_ifs
  · simp
  · exact hS
  · simp

private theorem mul_inv_pow_sum_le_sq {q w : ℝ} (hq : 2 ≤ q) (hw : w ≤ q) :
    w * (1 / q ^ 32 + 1 / q ^ 60) ≤ (1 / q ^ 15) ^ 2 := by
  have hq₀ : 0 < q := by linarith
  have h₁ : 1 / q ^ 60 ≤ 1 / q ^ 32 :=
    one_div_pow_le_one_div_pow_of_le (by linarith) (by norm_num)
  have h₂ : q * (2 / q ^ 32) = 2 / q ^ 31 := by field_simp
  have h₃ : (1 / q ^ 15) ^ 2 = q / q ^ 31 := by field_simp
  calc w * (1 / q ^ 32 + 1 / q ^ 60) ≤ q * (2 / q ^ 32) :=
        mul_le_mul hw (by linarith [show 2 / q ^ 32 = 1 / q ^ 32 + 1 / q ^ 32 by ring])
          (by positivity) hq₀.le
    _ ≤ (1 / q ^ 15) ^ 2 := by
        rw [h₂, h₃]
        gcongr

private theorem centered_box_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) :
    u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left,
    MetricCone.box_comm, Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

private theorem normFromZero_centered_add_smul_le {A : ArithmeticModel} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    norm2 (y ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 ≤ norm2 y.center2 + k := by
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass
  have h₁ : norm2 (Filtration2.indicator2 T) ≤ 1 := by
    have h₂ := (Filtration2.val_le_total T).trans_eq hm
    rw [← Filtration2.norm_indicator_sq] at h₂
    nlinarith [normOf_nonneg (Filtration2.indicator2 T)]
  have h₃ := (Filtration2.norm_truncation_le hm (Filtration2.indicator2 T)).trans h₁
  rw [← centered_box_centered, Filtration2.truncation_smul]
  have h₄ : norm2 (y.center2 ⊞₂ (k : ℝ≥0) • (Filtration2.indicator2 T).center2) ≤
      norm2 y.center2 + norm2 ((k : ℝ≥0) • (Filtration2.indicator2 T).center2) := by
    simpa [MetricCone.norm2] using MetricCone.dist_box_eq_of_compatible y.center2 ((k : ℝ≥0) • (Filtration2.indicator2 T).center2) 0 0
  rw [normOf_smul, NNReal.coe_natCast] at h₄
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

namespace PrimeFrame.StageRepresentatives
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : PrimeFrame K dep τ}
  (V : a.StageRepresentatives)

private theorem eval_defect_error_terms_le (h : K.NumericalBounds3) (k hxPolar ny : ℝ) (hk₁ : K.heightError 4 ≤ k)
    (hk₂ : k ≤ 2 * K.heightError 4) (hnx : hxPolar ≤ K.Q * K.lambdaScale) (hny : ny ≤ hxPolar + k) :
    K.heightError 10 * ny +
        (K.Q : ℝ) ^ 11 * K.lambdaScale * (K.heightError 60 + k / (K.Q : ℝ) ^ 15 + K.level.stepApproximationError)
            +
        K.heightError 40 + 2 * K.heightError 9 * K.lambdaScale + k ^ 2 / 2 +
        K.heightError 10 * (2 * hxPolar + k) + 1 / (K.Q : ℝ) ^ 60 ≤
      k * K.heightError 3 := by
  have hComp2 := h.lambda_pos
  have hk₀ : 0 ≤ k := (h.scaled_lambda_pos 4).le.trans hk₁
  have e₁ : (K.Q : ℝ) ^ 11 * K.heightError 60 = K.heightError 49 := h.q_pow_mul_scaled_lambda rfl
  have e₂ : (K.Q : ℝ) ^ 11 * K.heightError 19 = K.heightError 8 := h.q_pow_mul_scaled_lambda rfl
  have e₃ : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.heightError 19 := by
    rw [div_le_iff₀ (h.q_pow_pos 15)]
    have : (K.Q : ℝ) ^ 15 * K.heightError 19 = K.heightError 4 := h.q_pow_mul_scaled_lambda rfl
    linarith
  have e₄ : K.lambdaScale * K.level.stepApproximationError ≤ K.heightError 60 := by
    rw [ScaleParameters.scaled_lambda_eq_div_pow, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h.trace.1 hComp2.le
  have f₁ := mul_le_mul_of_nonneg_left e₃ (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lambdaScale)
  have f₂ := mul_le_mul_of_nonneg_left e₄ (h.q_pow_pos 11).le
  have f₃ : (K.Q : ℝ) ^ 11 * K.lambdaScale * (2 * K.heightError 19) =
      2 * K.lambdaScale * K.heightError 8 := by
    rw [← e₂]; ring
  have f₄ : (K.Q : ℝ) ^ 11 * K.lambdaScale * (K.heightError 60 + k / (K.Q : ℝ) ^ 15 +
      K.level.stepApproximationError) =
      K.lambdaScale * ((K.Q : ℝ) ^ 11 * K.heightError 60) +
        (K.Q : ℝ) ^ 11 * K.lambdaScale * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lambdaScale * K.level.stepApproximationError) := by ring
  have hFirstLe := (h.scaled_lambda_pos 10).le
  have a₁ := mul_le_mul_of_nonneg_left hny hFirstLe
  have a₂ := mul_le_mul_of_nonneg_left hnx hFirstLe
  have a₃ : K.heightError 10 * (K.Q * K.lambdaScale) = K.heightError 9 * K.lambdaScale := by
    rw [← h.q_mul_scaled_lambda_succ 9]; ring
  have a₄ := mul_le_mul_of_nonneg_left hk₂ hk₀
  have b₁ : 1 / (K.Q : ℝ) ^ 60 ≤ K.heightError 60 := by
    rw [ScaleParameters.scaled_lambda_eq_div_pow]; gcongr; exact h.one_le_lambda
  have c₁ := mul_le_mul_of_nonneg_left (h.hundred_mul_scaled_lambda_le (show 3 < 4 by norm_num)) hk₀
  have c₂ := mul_le_mul_of_nonneg_left (h.hundred_mul_scaled_lambda_le (show 3 < 10 by norm_num)) hk₀
  have c₃ := mul_le_mul_of_nonneg_left (h.hundred_mul_scaled_lambda_le (by norm_num : 8 < 9)) hComp2.le
  have c₄ := mul_le_mul_of_nonneg_left (h.hundred_mul_scaled_lambda_le (by norm_num : 7 < 8)) hComp2.le
  have hC5 := mul_le_mul_of_nonneg_left (h.hundred_mul_scaled_lambda_le (by norm_num : 7 < 49)) hComp2.le
  have c₆ := h.hundred_mul_scaled_lambda_le (show 7 < 40 by norm_num)
  have hC7 := h.hundred_mul_scaled_lambda_le (show 7 < 49 by norm_num)
  have hScaleLe2 := h.hundred_mul_scaled_lambda_le (show 7 < 60 by norm_num)
  have hEight2 : K.heightError 7 ≤ K.lambdaScale * K.heightError 7 :=
    le_mul_of_one_le_left (h.scaled_lambda_pos 7).le h.one_le_lambda
  have p₁ : K.heightError 4 * K.heightError 3 = K.heightError 7 * K.lambdaScale :=
    K.scaled_lambda_mul 4 3
  have p₂ := mul_le_mul_of_nonneg_right hk₁ (h.scaled_lambda_pos 3).le
  have hBaseBound : 0 ≤ K.lambdaScale * K.heightError 7 := mul_nonneg hComp2.le (h.scaled_lambda_pos 7).le
  rw [f₄, e₁]
  linarith

theorem generated_eval_of_every_atom (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (x : LatticeExpression (G.StageDatum dep (ι → ℤ)))
    (hx : x.everyAtom a.admissibleStage) (hw : atomCount x ≤ K.Q) :
    A.Generated (x.eval V.stageSubobject) ∧ -d.deg (x.eval V.stageSubobject) ≤ (K.Q : ℝ) ^ 9 * K.D₀ ∧
      ∀ N : ℕ, Symmetrization.NearFixedOfApprox K.level a.frame ((N : ℝ≥0) • Filtration2.indicator2 (x.eval V.stageSubobject))
        (N / (K.Q : ℝ) ^ 15) (90 * K.π) ((K.Q : ℝ) ^ 9 * K.μ) := by
  have hc : atomCount x * (3 + 1) ≤ K.Q ^ 9 := by
    have := h.hundred_mul_q_pow_le_nat (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at this
    nlinarith
  have hc' : ((atomCount x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨hGenerated2, hdeg, B, hB, hMain2⟩ := PrimeFrame.approximatesResidues.eval h hs V.stageSubobject V.stageResidueFamily _ _ x
    (hx.mono fun i hi => (V.stage_approximation_bounds h hs i hi).1) hc
  have hfix := a.stabilizer_invariant_eval V.stageResidueFamily x fun i =>
    a.stabilizer_invariant_targetStep i.y i.s i.t (V.level i.s i.t i.β)
  refine ⟨hGenerated2, ?_, fun N => ⟨B, hB.trans (by gcongr; exact h.mu_nonneg), fun P hP hBControl E hE => ?_⟩⟩
  · nlinarith [h.degree_budget_pos]
  obtain ⟨hPrimeBound, hd⟩ := hMain2 P hP hBControl
  refine ⟨(N : ℝ≥0) • Filtration2.indicator2 (x.eval fun i => V.stageResidueFamily i P E), fun g hg => ?_, ?_⟩
  · change (A.res P).modularAction g _ = _
    rw [EquivariantModel.actOn_smul, modularAction_boolIndicator_of_fixed _ g (hfix P hP hPrimeBound E hE.1 g hg)]
  · rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, ArithmeticModel.reduce_indicator, NNReal.coe_natCast, div_eq_mul_one_div]
    gcongr
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [Filtration2.FiltrationGeometry.dist_indicator_sq]
    exact (hd E hE).trans (mul_inv_pow_sum_le_sq (by linarith [h.hundred_le_q_real])
      (by exact_mod_cast hw))

theorem eval_defect_le_gram_add_err (h : K.NumericalBounds3) (hs : DepthWeightBounds K dep τ) (ω : ι → ℝ≥0)
    (p : A.X a.q) (x : LatticeExpression (G.StageDatum dep (ι → ℤ))) (hω : ∀ l, ω l ≤ 1) (hp : (A.pl a.q).volume3 p = 0)
    (hRay : supportsWeight K a.q a.Λ a.frame ω p) (hx : x.everyAtom a.admissibleStage) (hw : atomCount x ≤ K.Q) :
    LocalDegreeBounds.adjustedDegree3 d a.q p (x.eval V.stageSubobject) ≤
      K.J * pairing2 (Filtration2.indicator2 (x.eval V.stageSubobject)).center2 (V.rep 0 fun β => ω (G.SignedDigitExpansion.slot β)).center2 +
        K.heightError 3 * K.J := by
  obtain ⟨-, hrp, -, hnx, hCoeff2⟩ := V.rep_spec 0 (fun β => ω (G.SignedDigitExpansion.slot β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.isFinite 0 (fun β => ω (G.SignedDigitExpansion.slot β))
  generalize V.rep 0 (fun β => ω (G.SignedDigitExpansion.slot β)) = y at hrp hnx hCoeff2 hfin ⊢
  obtain ⟨hT3, hHomogeneous, hApprox10⟩ := V.generated_eval_of_every_atom h hs x hx hw
  generalize x.eval V.stageSubobject = T at hT3 hHomogeneous hApprox10 ⊢
  obtain ⟨hk₁, hk₂, hk₀, hKBound⟩ := h.ceil_scaled_lambda_four_bounds
  generalize ⌈K.heightError 4⌉₊ = k at hk₁ hk₂ hk₀ hKBound
  have hQ : 1 ≤ K.Q ^ 10 := h.one_le_q_pow_nat 10
  have hLow4 : K.level.IsFiniteInf y := (hrp.1.to_test_filtration h hQ).low h
  have hind := ScaleParameters.test_indicator_and_box_sum h k hT3 hHomogeneous hKBound hrp.1
  have hShortSmul : K.level.IsFiniteInf ((k : ℝ≥0) • Filtration2.indicator2 T) := hind.1.low h
  obtain ⟨hdist, hb⟩ := hRay y (hrp.mono h (h.scaled_lambda_antitone (by norm_num)) (by norm_num) hQ)
  obtain ⟨-, -, -, -, -, -, -, -, -, hMainApp, -, -, hMono, -⟩ :=
    Symmetrization.symmetrization_laws_hold coupling_laws_hold height_prime_laws_hold TowerApproximation2.general_approximation_statements
  have hπ : 0 ≤ K.π := h.hProb2.1.le
  have hμ := h.mu_nonneg
  have hMonoY := hMono K.level a.frame y _ _ _ (K.heightError 60) (10 * K.π) K.μ (hrp.to_frame_control h) le_rfl
    (by push_cast; linarith) (by simp)
  have hMonoK := hMono K.level a.frame _ _ _ _ (k / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hApprox10 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.level.degreeErrorBudget ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (h.hundred_mul_q_pow_le_real (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (h.one_le_q_pow_real 9) hμ
    linarith [h.levelBounds3.2.1]
  have hFormula := hMono K.level a.frame _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hMainApp K.level a.frame y _ _ _ _ _ _ hMonoY hMonoK hLow4 hShortSmul) le_rfl le_rfl hm
  have htop := a.top _ _ hind.2
    (add_nonneg (add_nonneg (h.scaled_lambda_pos 60).le (by positivity)) (Real.sqrt_nonneg _)) hFormula
  have hCast : k ≤ K.level.absSum :=
    hKBound.trans ((Nat.le_mul_of_pos_left _ (h.one_le_q_pow_nat 60)).trans h.low.1)
  have hUpperBound7 := scaled_defect_le_gram_bound d K.level.hA8.box K.level.hOneLeFloor hCast hfin hLow4.2.1
      hT3 a.volume3 hp
    h.j_pos.le (h.scaled_lambda_pos 10).le hdist (hb y) htop hCoeff2
  have hC : K.level.scaleParameter2 * (K.level.absSum : ℝ) * Real.log (2 * K.level.absSum) ≤
      K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR : (1 : ℝ) ≤ K.level.absSum := by exact_mod_cast K.level.hOneLeFloor
    have hlog : Real.log (2 * K.level.absSum) ≤ 2 * K.level.absSum :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.level.scaleParameter2 * (K.level.absSum : ℝ) * Real.log (2 * K.level.absSum)
        ≤ K.level.scaleParameter2 * K.level.absSum * (2 * K.level.absSum) :=
          mul_le_mul_of_nonneg_left hlog (mul_nonneg K.level.hA8.nonneg (by linarith))
      _ = 2 * K.level.scaleParameter2 * (K.level.absSum : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := h.exponent_le_vanishing_bound
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (eval_defect_error_terms_le h k _ _ hk₁ hk₂ hnx
    (normFromZero_centered_add_smul_le y T k)) h.j_pos.le
  have hStepError : √(8 * (K.level.absSum : ℝ) * K.level.η) = K.level.stepApproximationError := rfl
  rw [hStepError] at hUpperBound7
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 hk₀ : (0 : ℝ) < k)
  linarith

end PrimeFrame.StageRepresentatives

end ArithBounds.InfiniteDepthScaling
