/- Reading edition
Combines circle average inequalities for logarithmic norms and Gram determinants with
frame comparisons and homogeneous polynomial bounds to derive an extension estimate.
-/

import P.Hyperbolicity.A.AnalyticImplicationsForPeriodWeights
import P.Hyperbolicity.M.MeromorphicLogarithmicCircleMean

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2

open ArithmeticCore.Hyperbolic2.ComplexBranchEstimates.PolynomialGrowthLowerLengthStep.MeromorphicLogarithmicCircleMean

private theorem sq_norm_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => by positivity

private theorem continuous_sq_norm {ι : Type} [Fintype ι] : Continuous fun v : ι → ℂ => normSq2 v := by
  unfold normSq2; fun_prop

private theorem continuous_gram_det {N k : ℕ} : Continuous fun B : Fin k → ComplexVec N => blockMinGram B := by
  unfold blockMinGram
  refine Complex.continuous_re.comp (Continuous.matrix_det ?_)
  refine continuous_matrix fun a b => ?_
  simp only [Matrix.of_apply, dotProduct]
  fun_prop

private theorem cont_diff_sq_norm2 {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => normSq2 y) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem sq_norm_pos_of_ne_zero {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold normSq2
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem analytic_at_pi_apply {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem analytic_at_mv_polynomial_eval3 {N : ℕ} {X : ℂ → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (analytic_at_pi_apply hX i)

private theorem analytic_at_frame_minor {N k : ℕ} {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => columnMinor (B w) α) z := by
  have h : (fun w => columnMinor (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [columnMinor, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact analytic_at_pi_apply (analytic_at_pi_apply hB (σ i)) (α i)

private theorem log_sq_norm_le_circle_average (hL : leviFormCalculus) (hD : diskGreenFormulas) (hG : GramExistenceAndDeterminantChange) {N : ℕ}
    {w : ℂ → ComplexVec N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (hNonzero : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (normSq2 (w 0)) ≤ Real.circleAverage (fun z => Real.log (normSq2 (w z))) 0 1 := by
  have hf : ∀ y : ComplexVec N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : ComplexVec N => Real.log (normSq2 y)) y := fun y hy =>
    (cont_diff_sq_norm2.contDiffAt.of_le (by norm_cast)).log (sq_norm_pos_of_ne_zero hy).ne'
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun z => Real.log (normSq2 (w z))) z := fun z hz =>
    (hf (w z) (hNonzero z hz)).comp z ((hw z hz).contDiffAt.restrict_scalars ℝ)
  have hDSpec := hD.1 _ hu
  have hint : 0 ≤ ∫ z in ball (0 : ℂ) 1, 2 / Real.pi * (-Real.log ‖z‖) *
      leviForm2 (fun z => Real.log (normSq2 (w z))) z 1 := by
    refine setIntegral_nonneg measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    have hLogEq : leviForm2 (fun z => Real.log (normSq2 (w z))) z 1 =
        leviForm2 (fun y : ComplexVec N => Real.log (normSq2 y)) (w z) (fderiv ℂ w z 1) :=
      hL.2.1 ℂ (ComplexVec N) (fun y => Real.log (normSq2 y)) w z 1 (hf (w z) (hNonzero z hz')) (hw z hz')
    have hNormBound := ((hG N 0).2 (w z) (hNonzero z hz')).2 (fderiv ℂ w z 1)
    have hLogNonneg69 : 0 ≤ -Real.log ‖z‖ :=
      neg_nonneg.2 (Real.log_nonpos (norm_nonneg z) (by simpa using (mem_ball_zero_iff.1 hz).le))
    rw [hLogEq, hNormBound.1]
    exact mul_nonneg (mul_nonneg (by positivity) hLogNonneg69) hNormBound.2.1
  linarith

private theorem log_gram_det_le_circle_average (hL : leviFormCalculus) (hD : diskGreenFormulas) (hG : GramExistenceAndDeterminantChange) {N k : ℕ}
    {B : ℂ → Fin k → ComplexVec N} (hB : AnalyticOnNhd ℂ B (closedBall 0 1))
    (hNonzero : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (B z)) :
    Real.log (blockMinGram (B 0)) ≤ Real.circleAverage (fun z => Real.log (blockMinGram (B z))) 0 1 := by
  set eqv := Fintype.equivFin (Fin k → Fin N)
  set w : ℂ → ComplexVec (Fintype.card (Fin k → Fin N)) := fun z β => columnMinor (B z) (eqv.symm β)
  have hGramEq15 : ∀ z, (k.factorial : ℝ) * blockMinGram (B z) = normSq2 (w z) := fun z => by
    have hInnerEq : normSq2 (w z) = normSq2 (columnMinor (B z)) := by
      unfold normSq2
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [hInnerEq]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < blockMinGram (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (hNonzero z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => analytic_at_frame_minor (hB z hz) _
  have hInnerPos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < normSq2 (w z) := fun z hz => by
    rw [← hGramEq15 z]
    exact mul_pos hfac (hpos z hz)
  have hwNeZeroBall : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := hInnerPos z hz
    rw [h] at h1
    simp [normSq2] at h1
  have hLogNonneg69 : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (blockMinGram (B z)) = Real.log (normSq2 (w z)) - Real.log k.factorial := fun z hz => by
    rw [← hGramEq15 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (normSq2 (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((cont_diff_sq_norm2.continuous.continuousAt.comp (hw z hz').continuousAt).log (hInnerPos z hz').ne').continuousWithinAt
  have key := log_sq_norm_le_circle_average hL hD hG hw hwNeZeroBall
  rw [hLogNonneg69 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (normSq2 (w z)) - Real.log k.factorial)
    (fun z hz => hLogNonneg69 z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem analytic_at_weighted_minor_form {N k : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) {X : ℂ → ComplexVec N}
    {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => partner_orientation_spec l (X w) (B w)) z := by
  unfold partner_orientation_spec
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  have hCoordAnalytic : AnalyticAt ℂ (fun w => X w i) z :=
    ((ContinuousLinearMap.proj i : ComplexVec N →L[ℂ] ℂ).analyticAt _).comp hX
  exact analyticAt_const.mul (hCoordAnalytic.mul (analytic_at_frame_minor hB α))

private theorem eval_smul_of_homogeneous26 {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
    (c : ℂ) (y : ComplexVec N) : MvPolynomial.eval (c • y) Q = c ^ e * MvPolynomial.eval y Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegreeSum : e = ∑ i, d i := by
    rw [hQ.degree_eq_sum_deg_support hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hDegreeSum]
  ring

private theorem sq_norm_smul {N : ℕ} (c : ℂ) (y : ComplexVec N) : normSq2 (c • y) = ‖c‖ ^ 2 * normSq2 y := by
  simp only [normSq2, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private theorem period_lift_zero_coord_eq_one {M n : ℕ} {C : Cone (M + 1) n} {Z : PeriodRepresentation n} (u : PeriodFrame C Z) {p : ComplexVec n × ℂ}
    (hp : p ∈ Z.periodPoints2) : u.trivialAbelianVariety p 0 = 1 := by
  have h := hp.2
  simp only [PeriodFrame.trivialAbelianVariety, PeriodRepresentation.normalizedPolynomialEval, u.num_zero, evalAt4]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem frame_minor_row_combination {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → ComplexVec N) (α : Fin k → Fin N) :
    columnMinor (fun a => ∑ b, A a b • F b) α = A.det * columnMinor F α := by
  unfold columnMinor
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem weighted_minor_form_row_combination {N k : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (y : ComplexVec N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → ComplexVec N) :
    partner_orientation_spec l y (fun a => ∑ b, A a b • F b) = A.det * partner_orientation_spec l y F := by
  simp only [partner_orientation_spec, frame_minor_row_combination, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem weighted_minor_form_smul_left {N k : ℕ} (l : Fin N → (Fin k → Fin N) → ℂ) (c : ℂ) (y : ComplexVec N)
    (F : Fin k → ComplexVec N) : partner_orientation_spec l (c • y) F = c * partner_orientation_spec l y F := by
  simp only [partner_orientation_spec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem gram_det_weighted_minor_comparison (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {M n : ℕ} {C : Cone (M + 1) n} {Z : PeriodRepresentation n}
    (u : PeriodFrame C Z) {boundConst3 : ℝ}
    (hBc : ∀ p ∈ Z.periodPoints2, normSq2 (u.trivialAbelianVariety p) * blockMinGram (fun a => Z.normalizedPolynomialEval (u.num a) u.e p) ≤
        boundConst3 * (‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1)) ∧
      ‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1) ≤
        boundConst3 * (normSq2 (u.trivialAbelianVariety p) * blockMinGram fun a => Z.normalizedPolynomialEval (u.num a) u.e p))
    {y : ComplexVec (M + 1)} {B : Fin (n + 1) → ComplexVec (M + 1)} (hy : C.IsFrame2 y B) {q : ComplexVec n × ℂ}
    (hq : q ∈ Z.periodPoints2) (hYEq14 : y = y 0 • u.trivialAbelianVariety q) :
    normSq2 y * blockMinGram B ≤ boundConst3 * (‖partner_orientation_spec u.coeff y B‖ ^ 2 * (1 + normSq2 q.1)) ∧
      ‖partner_orientation_spec u.coeff y B‖ ^ 2 * (1 + normSq2 q.1) ≤ boundConst3 * (normSq2 y * blockMinGram B) := by
  obtain ⟨hyp, hyT, -⟩ := hy
  set x := u.trivialAbelianVariety q with hxDef
  set F : Fin (n + 1) → ComplexVec (M + 1) := fun a => Z.normalizedPolynomialEval (u.num a) u.e q with hFDef
  have hfr : C.IsFrame2 x F := u.frame q hq
  have hl : y 0 ≠ 0 := by
    intro h
    apply hyp.1
    rw [hYEq14, h, zero_smul]
  have hx : (y 0)⁻¹ • y = x := by
    calc (y 0)⁻¹ • y = (y 0)⁻¹ • (y 0 • x) := congrArg (fun v => (y 0)⁻¹ • v) hYEq14
      _ = x := by rw [smul_smul, inv_mul_cancel₀ hl, one_smul]
  have hBInSpan : ∀ a, B a ∈ Submodule.span ℂ (Set.range F) := by
    intro a
    have ht : C.IsTangent2 x (B a) := by
      have := (((hC (M + 1) n C).2.2 y hyp).1 (y 0)⁻¹ (inv_ne_zero hl)).2 (B a) (hyT a)
      rwa [hx] at this
    exact ((hC (M + 1) n C).2.2 x hfr.1).2.2.1 F hfr (B a) ht
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hBInSpan a)
  have hB : B = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have hGramEq15 : blockMinGram B = ‖(Matrix.of A).det‖ ^ 2 * blockMinGram F := by
    rw [hB]
    exact ((hG (M + 1) (n + 1)).1 F).2.2 (Matrix.of A)
  have hOrientDet : partner_orientation_spec u.coeff y B = (Matrix.of A).det * (y 0 * partner_orientation_spec u.coeff x F) := by
    have h := weighted_minor_form_row_combination u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← weighted_minor_form_smul_left, ← hYEq14]
  have hn : normSq2 y = ‖y 0‖ ^ 2 * normSq2 x := by
    calc normSq2 y = normSq2 (y 0 • x) := congrArg normSq2 hYEq14
      _ = _ := sq_norm_smul _ _
  obtain ⟨h1, h2⟩ := hBc q hq
  have hP : ‖partner_orientation_spec u.coeff y B‖ ^ 2 = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖partner_orientation_spec u.coeff x F‖ ^ 2 := by
    rw [hOrientDet, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc normSq2 y * blockMinGram B = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (normSq2 x * blockMinGram F) := by rw [hn, hGramEq15]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (boundConst3 * (‖partner_orientation_spec u.coeff x F‖ ^ 2 * (1 +          normSq2 q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = boundConst3 * (‖partner_orientation_spec u.coeff y B‖ ^ 2 * (1 + normSq2 q.1)) := by rw [hP]; ring
  · calc ‖partner_orientation_spec u.coeff y B‖ ^ 2 * (1 + normSq2 q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖partner_orientation_spec u.coeff x F‖ ^ 2 * (1 + normSq2 q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (boundConst3 * (normSq2 x * blockMinGram F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = boundConst3 * (normSq2 y * blockMinGram B) := by rw [hn, hGramEq15]; ring

private theorem homogeneous_eval_frame_bound (hG : GramExistenceAndDeterminantChange) (hC : ConeGeometry3) {M n e m j : ℕ} {C : Cone (M + 1) n}
    {Z : PeriodRepresentation n} (u : PeriodFrame C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c boundConst3 : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.periodPoints2, normSq2 (u.trivialAbelianVariety p) * blockMinGram (fun a => Z.normalizedPolynomialEval (u.num a) u.e p) ≤
        boundConst3 * (‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1)) ∧
      ‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1) ≤
        boundConst3 * (normSq2 (u.trivialAbelianVariety p) * blockMinGram fun a => Z.normalizedPolynomialEval (u.num a) u.e p))
    (hcov : ∀ y ∈ C.periodPoints2, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.periodPoints2, y = y 0 • u.trivialAbelianVariety p)
    (hbound : ∀ p ∈ Z.periodPoints2, ‖MvPolynomial.eval (u.trivialAbelianVariety p) A‖ ^ 2 * normSq2 (u.trivialAbelianVariety p) ^ ((n + 2) * m) ≤
      c * ‖MvPolynomial.eval (u.trivialAbelianVariety p) B‖ ^ 2 * (1 + normSq2 p.1) ^ j)
    {y : ComplexVec (M + 1)} {F : Fin (n + 1) → ComplexVec (M + 1)} (hy : C.IsFrame2 y F) (hEvalNe46 : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖partner_orientation_spec u.coeff y F‖ ^ (2 * j) * normSq2 y ^ ((n + 2) * m) ≤
      c * boundConst3 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * ((n + 2) * m)) * (normSq2 y * blockMinGram F) ^ j := by
  obtain ⟨q, hq, hYEq14⟩ := hcov y hy.1 hEvalNe46
  set x := u.trivialAbelianVariety q with hxDef
  set E := (n + 2) * m with hE
  have hEvalAScale : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) hYEq14]
    exact eval_smul_of_homogeneous26 hA _ _
  have hEvalBScale : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) hYEq14]
    exact eval_smul_of_homogeneous26 hB _ _
  have hn : normSq2 y = ‖y 0‖ ^ 2 * normSq2 x := by
    calc normSq2 y = normSq2 (y 0 • x) := congrArg normSq2 hYEq14
      _ = _ := sq_norm_smul _ _
  have hb := hbound q hq
  have hpc := (gram_det_weighted_minor_comparison hG hC u hBc hy hq hYEq14).2
  have hs : 0 ≤ ‖partner_orientation_spec u.coeff y F‖ ^ 2 * (1 + normSq2 q.1) := by
    have := sq_norm_nonneg q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖partner_orientation_spec u.coeff y F‖ ^ (2 * j) * normSq2 y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖partner_orientation_spec u.coeff y F‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * normSq2 x ^ E) := by
        rw [hEvalAScale, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖partner_orientation_spec u.coeff y F‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + normSq2 q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (‖partner_orientation_spec u.coeff y F‖ ^ 2 * (1 + normSq2 q.1)) ^ j := by
        rw [hEvalBScale, norm_mul, norm_pow, mul_pow (‖partner_orientation_spec u.coeff y F‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (boundConst3 * (normSq2 y * blockMinGram F)) ^ j := by
        gcongr
    _ = c * boundConst3 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (normSq2 y * blockMinGram F) ^ j := by
        rw [mul_pow]
        ring

private theorem weighted_log_comparison_bound {m j δ n t E κ gLog2 nLog2 sumBound7 gBound8 nBound4 sumLog2 a P b c q : ℝ} (hE : E = (n + 2) * m)
    (ht : t = (1 + δ) * m - j) (htNonneg7 : 0 ≤ t) (hj : 0 ≤ j) (hIndexJ : sumLog2 ≤ sumBound7) (hS : sumLog2 = a + j * P - b)
    (hP : nLog2 + gLog2 ≤ c + 2 * P + q) (hg : gLog2 ≤ gBound8) (hn : nLog2 ≤ nBound4) :
    m * ((1 + δ) * gLog2 - (n + 1 - δ) * nLog2) - (-E * nLog2 + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * sumBound7 + t * (gBound8 + nBound4) - κ := by
  subst hE ht
  nlinarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) htNonneg7]

theorem extension_input : PolynomialGrowthLowerLengthStep := by
  intro hL hD hG hC M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨boundConst3, hBc⟩ := u.compare
  have hBoundAtPoints : ∀ p ∈ Z.periodPoints2, normSq2 (u.trivialAbelianVariety p) * blockMinGram (fun a => Z.normalizedPolynomialEval (u.num a) u.e p) ≤
        boundConst3 * (‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1)) ∧
      ‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1) ≤
        boundConst3 * (normSq2 (u.trivialAbelianVariety p) * blockMinGram fun a => Z.normalizedPolynomialEval (u.num a) u.e p) := hBc
  have hfr : C.IsFrame2 (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p := u.frame p hp
  have hx0 : u.trivialAbelianVariety p 0 = 1 := period_lift_zero_coord_eq_one u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, hBNeZero⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < normSq2 (u.trivialAbelianVariety p) := sq_norm_pos_of_ne_zero hfr.1.1
  have hgp : 0 < blockMinGram (fun a => Z.normalizedPolynomialEval (u.num a) u.e p) := ((hG _ _).1 _).2.1.2 hfr.2.2
  have hnp : 0 < 1 + normSq2 p.1 := by linarith [sq_norm_nonneg p.1]
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval (u.trivialAbelianVariety p) A‖ ^ 2 * normSq2 (u.trivialAbelianVariety p) ^ ((n + 2) * m) :=
      mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval (u.trivialAbelianVariety p) B‖ ^ 2 * (1 + normSq2 p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have hReductionPos : 0 < boundConst3 := by
    have h1 := (hBoundAtPoints p hp).1
    by_contra h
    push Not at h
    have : boundConst3 * (‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) fun a => Z.normalizedPolynomialEval (u.num a) u.e p‖ ^ 2 * (1 + normSq2 p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set E := (n + 2) * m with hE
  set κ := c * boundConst3 ^ j with hκ
  have hKappaPos : 0 < κ := mul_pos hc (pow_pos hReductionPos _)
  set A₁ := -(E : ℝ) * Real.log (normSq2 (u.trivialAbelianVariety p)) + j * (Real.log boundConst3 + Real.log (1 + normSq2 p.1)) -
    2 * Real.log ‖MvPolynomial.eval (u.trivialAbelianVariety p) A‖ + 2 * Real.log ‖MvPolynomial.eval (u.trivialAbelianVariety p) B‖ +
    Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X F hX hF hXZero hXPoly

  have hXNeZero : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hXPoly z hz).1.1
  have hXCont : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have hFc : ContinuousOn F (closedBall 0 1) := hF.continuousOn
  have hSphereSub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * partner_orientation_spec u.coeff (X z) (F z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * partner_orientation_spec u.coeff (X z) (F z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (analytic_at_mv_polynomial_eval3 (hX z hz) A).mul ((analytic_at_weighted_minor_form u.coeff (hX z hz) (hF z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (analytic_at_mv_polynomial_eval3 (hX z hz) B).mul
      ((((ContinuousLinearMap.proj 0 : ComplexVec (M + 1) →L[ℂ] ℂ).analyticAt _).comp (hX z hz)).pow E)
  have hSMeromorphic : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := gram_det_weighted_minor_comparison hG hC u hBoundAtPoints (y := X 0) (B := F 0) (hXPoly 0 (by simp)) hp
    (by rw [hXZero, hx0, one_smul])
  rw [hXZero] at hP0
  have hg0 : 0 < blockMinGram (F 0) := ((hG _ _).1 _).2.1.2 (hXPoly 0 (by simp)).2.2
  have hOrientNeZero : partner_orientation_spec u.coeff (u.trivialAbelianVariety p) (F 0) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have hEvalBNeZero : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [hXZero, hx0, one_pow, mul_one]; exact hBNeZero
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) hEvalBNeZero
  have hS0NeZero : S 0 ≠ 0 := by
    simp only [hS, hXZero]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ hOrientNeZero)) ?_
    rw [hx0, one_pow, mul_one]; exact hBNeZero
  set Φ : ℂ → ℝ := fun z => κ * (normSq2 (X z) * blockMinGram (F z)) ^ j / normSq2 (X z) ^ E with hΦ
  have hNormSqLePhi : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < normSq2 (X z) := sq_norm_pos_of_ne_zero (hXNeZero z hz)
    have hGramPos4 : 0 < blockMinGram (F z) := ((hG _ _).1 _).2.1.2 (hXPoly z hz).2.2
    have hPhiNonneg : 0 ≤ Φ z := by positivity
    by_cases hEvalBNe3 : MvPolynomial.eval (X z) B = 0
    · simp [hS, hEvalBNe3, hPhiNonneg]
    obtain ⟨q, hq, hYEq14⟩ := hcov (X z) (hXPoly z hz).1 hEvalBNe3
    have hHeadNe2 : X z 0 ≠ 0 := by
      intro h0; apply hXNeZero z hz; rw [hYEq14, h0, zero_smul]
    have hLocalBound2 := homogeneous_eval_frame_bound hG hC u hA hB hc.le hBoundAtPoints hcov hbound (hXPoly z hz) hEvalBNe3
    have hNormSqPos : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero hEvalBNe3 (pow_ne_zero _ hHeadNe2)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ hNormSqPos (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * partner_orientation_spec u.coeff (X z) (F z) ^ j‖ ^ 2 * normSq2 (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖partner_orientation_spec u.coeff (X z) (F z)‖ ^ (2 * j) * normSq2 (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * boundConst3 ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (normSq2 (X z) * blockMinGram (F z)) ^ j := hLocalBound2
      _ = κ * (normSq2 (X z) * blockMinGram (F z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring

  set logNormS : ℂ → ℝ := fun z => Real.log ‖S z‖ with hLogLeS
  set logGram : ℂ → ℝ := fun z => Real.log (blockMinGram (F z)) with hLocalBound
  set logNormX : ℂ → ℝ := fun z => Real.log (normSq2 (X z)) with hTermDef2
  have hLogBound : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * logNormS z ≤ Real.log κ + j * (logNormX z + logGram z) - E * logNormX z := by
    intro z hz hSNe3
    have hnz : 0 < normSq2 (X z) := sq_norm_pos_of_ne_zero (hXNeZero z hz)
    have hGramPos4 : 0 < blockMinGram (F z) := ((hG _ _).1 _).2.1.2 (hXPoly z hz).2.2
    have h1 := Real.log_le_log (by positivity) (hNormSqLePhi z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul hKappaPos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' hGramPos4.ne'] at h1
    simp only [hLogLeS, hTermDef2, hLocalBound]
    push_cast at h1 ⊢
    linarith
  have hLogGramCont : ContinuousOn logGram (closedBall 0 1) := fun z hz =>
    (continuous_gram_det.continuousAt.comp_continuousWithinAt (hFc z hz)).log
      (((hG _ _).1 _).2.1.2 (hXPoly z hz).2.2).ne'
  have hLogNormXCont : ContinuousOn logNormX (closedBall 0 1) := fun z hz =>
    (continuous_sq_norm.continuousAt.comp_continuousWithinAt (hXCont z hz)).log (sq_norm_pos_of_ne_zero (hXNeZero z hz)).ne'
  have hLogGramInteg : CircleIntegrable logGram 0 1 := (hLogGramCont.mono hSphereSub).circleIntegrable zero_le_one
  have hLogNormXInteg : CircleIntegrable logNormX 0 1 := (hLogNormXCont.mono hSphereSub).circleIntegrable zero_le_one
  have hLogNormSInteg : CircleIntegrable logNormS 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => hSMeromorphic z (hSphereSub (by simpa using hz))
  have hProjEq : (fun z => weightedLogGramPotential δ 0 (X z) (F z)) = fun z => (1 + δ) * logGram z - (n + 1 - δ) * logNormX z := by
    funext z; simp [weightedLogGramPotential, hLocalBound, hTermDef2]
  have hProjIntegrable : CircleIntegrable (fun z => weightedLogGramPotential δ 0 (X z) (F z)) 0 1 := by
    rw [hProjEq]
    exact (ContinuousOn.sub (continuousOn_const.mul hLogGramCont) (continuousOn_const.mul hLogNormXCont)).mono hSphereSub
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have htNonneg7 : 0 ≤ t := by rw [ht]; linarith
  have hMPos : (0 : ℝ) < m := by exact_mod_cast hm
  set R : ℂ → ℝ := fun z => (2 * logNormS z + t * (logGram z + logNormX z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => logNormS (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hLogNormSInteg
    have a2 : IntervalIntegrable (fun θ => logGram (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hLogGramInteg
    have a3 : IntervalIntegrable (fun θ => logNormX (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hLogNormXInteg
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have hRLeProj : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ weightedLogGramPotential δ 0 (X z) (F z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      analytic_at_mv_polynomial_eval3 (hX z hz) _
    have hEvalABNeZero : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [hXZero, map_mul]; exact mul_ne_zero hAx hBNeZero
    filter_upwards [eventually_ne_zero_on_unit_circle hH hEvalABNeZero, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := hSphereSub hzs
    rw [map_mul] at hz
    obtain ⟨hAAux, hEvalBNe3⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, hYEq14⟩ := hcov (X z) (hXPoly z hzb).1 hEvalBNe3
    have hHeadNe2 : X z 0 ≠ 0 := by
      intro h0; apply hXNeZero z hzb; rw [hYEq14, h0, zero_smul]
    have hPz : partner_orientation_spec u.coeff (X z) (F z) ≠ 0 := by
      have hc1 := (gram_det_weighted_minor_comparison hG hC u hBoundAtPoints (hXPoly z hzb) hq hYEq14).1
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (sq_norm_pos_of_ne_zero (hXNeZero z hzb)) (((hG _ _).1 _).2.1.2 (hXPoly z hzb).2.2)]
    have hSNe3 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero hAAux (pow_ne_zero _ hPz)) (mul_ne_zero hEvalBNe3 (pow_ne_zero _ hHeadNe2))
    have h1 := hLogBound z hzb hSNe3
    have h2 : weightedLogGramPotential δ 0 (X z) (F z) = (1 + δ) * logGram z - (n + 1 - δ) * logNormX z := congrFun hProjEq z
    rw [h2, hR, div_le_iff₀ hMPos]
    have hTExpand : t * (logGram z + logNormX z) = (1 + δ) * m * logGram z + (1 + δ) * m * logNormX z - j * logGram z - j * logNormX z := by
      rw [ht]; ring
    simp only [hE] at h1
    push_cast at h1
    linarith
  have hJensen := circleAverage_mono_codiscrete iR hProjIntegrable hRLeProj
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage logNormS 0 1 +
      t * (Real.circleAverage logGram 0 1 + Real.circleAverage logNormX 0 1) - Real.log κ) / m :=
    circle_average_affine_combination_div hLogNormSInteg hLogGramInteg hLogNormXInteg 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => normSq2 (X z)) (closedBall 0 1) := continuous_sq_norm.comp_continuousOn hXCont
  have hGramCont : ContinuousOn (fun z => blockMinGram (F z)) (closedBall 0 1) := continuous_gram_det.comp_continuousOn hFc
  have hPhiCont : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul hGramCont).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (sq_norm_pos_of_ne_zero (hXNeZero z hz)).ne'
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hPhiCont
  have hSBounded : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K, fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := hNormSqLePhi z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK z hz)
      nlinarith [le_max_right 1 K]
  have hIndexJ : Real.log ‖S 0‖ ≤ Real.circleAverage logNormS 0 1 := log_norm_zero_le_circleAverage hSMeromorphic hS0 hS0NeZero hSBounded
  have hLogNormXSubmean : logNormX 0 ≤ Real.circleAverage logNormX 0 1 := log_sq_norm_le_circle_average hL hD hG hX hXNeZero
  have hSubmeanBox : logGram 0 ≤ Real.circleAverage logGram 0 1 :=
    log_gram_det_le_circle_average hL hD hG hF fun z hz => (hXPoly z hz).2.2
  have hBlockAtZero : logNormX 0 = Real.log (normSq2 (u.trivialAbelianVariety p)) := by simp only [hTermDef2, hXZero]
  have hLogS0 : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval (u.trivialAbelianVariety p) A‖ +
      j * Real.log ‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) (F 0)‖ - Real.log ‖MvPolynomial.eval (u.trivialAbelianVariety p) B‖ := by
    simp only [hS, hXZero, hx0, one_pow, mul_one]
    rw [norm_div, norm_mul, norm_pow, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hLogSumLe : Real.log (normSq2 (u.trivialAbelianVariety p)) + Real.log (blockMinGram (F 0)) ≤
      Real.log boundConst3 + 2 * Real.log ‖partner_orientation_spec u.coeff (u.trivialAbelianVariety p) (F 0)‖ + Real.log (1 + normSq2 p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul hReductionPos.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hProjAtZero : weightedLogGramPotential δ 0 (u.trivialAbelianVariety p) (F 0) = (1 + δ) * logGram 0 - (n + 1 - δ) * logNormX 0 := by
    rw [← hXZero]; exact congrFun hProjEq 0
  have hEEq : (E : ℝ) = (n + 2) * m := by simp only [hE]; push_cast; ring
  have key : m * ((1 + δ) * logGram 0 - (n + 1 - δ) * logNormX 0) - A₁ ≤
      2 * Real.circleAverage logNormS 0 1 + t * (Real.circleAverage logGram 0 1 + Real.circleAverage logNormX 0 1) -
        Real.log κ := by
    rw [hA₁, ← hBlockAtZero]
    rw [← hBlockAtZero] at hLogSumLe
    exact weighted_log_comparison_bound hEEq ht htNonneg7 (Nat.cast_nonneg j) hIndexJ hLogS0 hLogSumLe hSubmeanBox hLogNormXSubmean
  rw [hProjAtZero]
  calc (1 + δ) * logGram 0 - (n + 1 - δ) * logNormX 0 - A₁ / m
      = (m * ((1 + δ) * logGram 0 - (n + 1 - δ) * logNormX 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ hMPos.ne']
    _ ≤ (2 * Real.circleAverage logNormS 0 1 + t * (Real.circleAverage logGram 0 1 + Real.circleAverage logNormX 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key hMPos.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := hJensen

end ArithmeticCore.Hyperbolic2
