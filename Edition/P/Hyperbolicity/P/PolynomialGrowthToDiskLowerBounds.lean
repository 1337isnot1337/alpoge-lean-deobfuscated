/- Reading edition
Combines frame comparison, homogeneous polynomial growth and logarithmic circle average
inequalities to derive a disk lower bound where both homogeneous polynomials are nonzero.
-/

import P.Hyperbolicity.P.ProofStepInterfaceProps
import P.Hyperbolicity.M.MeromorphicLogarithmicCircleMean

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace ArithmeticCore.Hyperbolic2.Log2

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

private theorem contDiff_sq_norm {ι : Type} [Fintype ι] : ContDiff ℝ ∞ (fun y : ι → ℂ => normSq2 y) := by
  unfold normSq2
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

private theorem sq_norm_pos_of_ne_zero {ι : Type} [Fintype ι] {y : ι → ℂ} (hy : y ≠ 0) : 0 < normSq2 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  have hi' : y i ≠ 0 := by simpa using hi
  unfold normSq2
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi') 2)
    (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private theorem analyticAt_component {ι : Type} [Fintype ι] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → ι → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (i : ι) : AnalyticAt ℂ (fun w => f w i) z :=
  analyticAt_pi_iff.1 hf i

private theorem analyticAt_polynomial_eval {N : ℕ} {X : ℂ → ComplexVec N} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (Q : MvPolynomial (Fin N) ℂ) : AnalyticAt ℂ (fun w => MvPolynomial.eval (X w) Q) z := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (analyticAt_component hX i)

private theorem analyticAt_frame_minor {N k : ℕ} {B : ℂ → Fin k → ComplexVec N} {z : ℂ} (hB : AnalyticAt ℂ B z)
    (α : Fin k → Fin N) : AnalyticAt ℂ (fun w => columnMinor (B w) α) z := by
  have h : (fun w => columnMinor (B w) α) =
      fun w => ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℂ) * ∏ i, B w (σ i) (α i) := by
    funext w
    simp [columnMinor, Matrix.det_apply']
  rw [h]
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ => ?_)
  exact analyticAt_component (analyticAt_component hB (σ i)) (α i)

private theorem analytic_at_value_frame2 {N n : ℕ} (C : Pair N n) {X : ℂ → ComplexVec N} {c : ℂ → Fin n → ComplexVec C.R}
    {z : ℂ} (hX : AnalyticAt ℂ X z) (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun w => C.valueFrame (X w) (c w)) z := by
  refine AnalyticAt.pi fun b => ?_
  cases b using Fin.cases with
  | zero =>
    simp only [Pair.valueFrame, Fin.cons_zero]
    exact AnalyticAt.pi fun a => analyticAt_polynomial_eval hX _
  | succ j =>
    simp only [Pair.valueFrame, Fin.cons_succ]
    exact AnalyticAt.pi fun l => Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_component (analyticAt_component hc j) i).mul (analyticAt_polynomial_eval hX _)

private theorem log_sq_norm_le_circle_average (hL : leviFormCalculus) (hD : diskGreenFormulas) (hG : GramExistenceAndDeterminantChange) {N : ℕ}
    {w : ℂ → ComplexVec N} (hw : AnalyticOnNhd ℂ w (closedBall 0 1)) (hNonzero : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0) :
    Real.log (normSq2 (w 0)) ≤ Real.circleAverage (fun z => Real.log (normSq2 (w z))) 0 1 := by
  have hf : ∀ y : ComplexVec N, y ≠ 0 → ContDiffAt ℝ 2 (fun y : ComplexVec N => Real.log (normSq2 y)) y := fun y hy =>
    (contDiff_sq_norm.contDiffAt.of_le (by norm_cast)).log (sq_norm_pos_of_ne_zero hy).ne'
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
  have hGramEq14 : ∀ z, (k.factorial : ℝ) * blockMinGram (B z) = normSq2 (w z) := fun z => by
    have hInnerEq : normSq2 (w z) = normSq2 (columnMinor (B z)) := by
      unfold normSq2
      exact Fintype.sum_equiv eqv.symm _ _ fun β => rfl
    rw [hInnerEq]
    exact ((hG N k).1 (B z)).1
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < blockMinGram (B z) := fun z hz => ((hG N k).1 (B z)).2.1.2 (hNonzero z hz)
  have hfac : (0 : ℝ) < k.factorial := by positivity
  have hw : AnalyticOnNhd ℂ w (closedBall 0 1) := fun z hz =>
    AnalyticAt.pi fun β => analyticAt_frame_minor (hB z hz) _
  have hInnerPos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < normSq2 (w z) := fun z hz => by
    rw [← hGramEq14 z]
    exact mul_pos hfac (hpos z hz)
  have hwNeZeroBall : ∀ z ∈ closedBall (0 : ℂ) 1, w z ≠ 0 := fun z hz h => by
    have h1 := hInnerPos z hz
    rw [h] at h1
    simp [normSq2] at h1
  have hLogNonneg69 : ∀ z ∈ closedBall (0 : ℂ) 1,
      Real.log (blockMinGram (B z)) = Real.log (normSq2 (w z)) - Real.log k.factorial := fun z hz => by
    rw [← hGramEq14 z, Real.log_mul hfac.ne' (hpos z hz).ne']
    ring
  have hcont : ContinuousOn (fun z => Real.log (normSq2 (w z))) (sphere 0 1) := fun z hz =>
    have hz' : z ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hz
    ((contDiff_sq_norm.continuous.continuousAt.comp (hw z hz').continuousAt).log (hInnerPos z hz').ne').continuousWithinAt
  have key := log_sq_norm_le_circle_average hL hD hG hw hwNeZeroBall
  rw [hLogNonneg69 0 (by simp), Real.circleAverage_congr_sphere (f₂ := fun z => Real.log (normSq2 (w z)) - Real.log k.factorial)
    (fun z hz => hLogNonneg69 z (sphere_subset_closedBall (by simpa using hz))),
    Real.circleAverage_fun_sub (hcont.circleIntegrable zero_le_one) (circleIntegrable_const _ _ _),
    Real.circleAverage_const]
  linarith

private theorem analyticAt_minor_pairing {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) {X : ℂ → ComplexVec N}
    {B : ℂ → Fin k → ComplexVec P} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z) :
    AnalyticAt ℂ (fun w => partner_orientation_spec l (X w) (B w)) z := by
  unfold partner_orientation_spec
  refine Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun α _ => ?_
  exact analyticAt_const.mul ((analyticAt_component hX i).mul (analyticAt_frame_minor hB α))

private theorem eval_smul_of_homogeneous30 {N e : ℕ} {Q : MvPolynomial (Fin N) ℂ} (hQ : Q.IsHomogeneous e)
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

private theorem period_frame_first_coord_eq_one {M n : ℕ} {C : Pair (M + 1) n} {Z : PeriodRepresentation n} (u : PeriodFrame C Z) {p : ComplexVec n × ℂ}
    (hp : p ∈ Z.periodPoints2) : Z.normalizedPolynomialEval u.num 1 p 0 = 1 := by
  have h := hp.2
  simp only [PeriodRepresentation.normalizedPolynomialEval, u.num_zero, evalAt4]
  rw [Polynomial.eval₂_C, map_pow]
  exact div_self (pow_ne_zero _ h)

private theorem frame_minor_row_combination2 {N k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → ComplexVec N) (α : Fin k → Fin N) :
    columnMinor (fun a => ∑ b, A a b • F b) α = A.det * columnMinor F α := by
  unfold columnMinor
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  simp [Matrix.mul_apply, Finset.sum_apply]

private theorem minor_pairing_row_combination {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (y : ComplexVec N)
    (A : Matrix (Fin k) (Fin k) ℂ) (F : Fin k → ComplexVec P) :
    partner_orientation_spec l y (fun a => ∑ b, A a b • F b) = A.det * partner_orientation_spec l y F := by
  simp only [partner_orientation_spec, frame_minor_row_combination2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem minor_pairing_smul {N k P : ℕ} (l : Fin N → (Fin k → Fin P) → ℂ) (c : ℂ) (y : ComplexVec N)
    (F : Fin k → ComplexVec P) : partner_orientation_spec l (c • y) F = c * partner_orientation_spec l y F := by
  simp only [partner_orientation_spec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem minor_comparison_of_scaled_frame (hG : GramExistenceAndDeterminantChange) (hPL : PairFrameProperties) {M n : ℕ} {C : Pair (M + 1) n} {Z : PeriodRepresentation n}
    (u : PeriodFrame C Z) {constC6 : ℝ}
    (hBc : ∀ p ∈ Z.periodPoints2, ∀ W, W = C.valueFrame (Z.normalizedPolynomialEval u.num 1 p) (fun j => Z.normalizedPolynomialEval (u.lift j) 1 p) →
      normSq2 (Z.normalizedPolynomialEval u.num 1 p) * blockMinGram W ≤ constC6 * (‖partner_orientation_spec u.coeff (Z.normalizedPolynomialEval u.num 1 p) W‖ ^ 2 * (1 + normSq2 p.1)) ∧
      ‖partner_orientation_spec u.coeff (Z.normalizedPolynomialEval u.num 1 p) W‖ ^ 2 * (1 + normSq2 p.1) ≤ constC6 * (normSq2 (Z.normalizedPolynomialEval u.num 1 p) * blockMinGram W))
    {y : ComplexVec (M + 1)} {c : Fin n → ComplexVec C.R} (hy : C.IsPolyBasis y c) {q : ComplexVec n × ℂ}
    (hq : q ∈ Z.periodPoints2) (hyEq8 : y = y 0 • Z.normalizedPolynomialEval u.num 1 q) :
    normSq2 y * blockMinGram (C.valueFrame y c) ≤ constC6 * (‖partner_orientation_spec u.coeff y (C.valueFrame y c)‖ ^ 2 * (1 + normSq2 q.1)) ∧
      ‖partner_orientation_spec u.coeff y (C.valueFrame y c)‖ ^ 2 * (1 + normSq2 q.1) ≤ constC6 * (normSq2 y * blockMinGram (C.valueFrame y c)) := by
  obtain ⟨hyp, -⟩ := hy
  set x := Z.normalizedPolynomialEval u.num 1 q with hxDef
  set L : Fin n → ComplexVec C.R := fun j => Z.normalizedPolynomialEval (u.lift j) 1 q with hLDef
  set F := C.valueFrame x L with hFDef
  have hxb : C.IsPolyBasis x L := (u.basis q hq).2
  have hl : y 0 ≠ 0 := fun h => hyp.1 (by rw [hyEq8, h, zero_smul])
  have hHomogScaling : ∀ {d : ℕ} {Q : MvPolynomial (Fin (M + 1)) ℂ}, Q.IsHomogeneous d →
      MvPolynomial.eval y Q = y 0 ^ d * MvPolynomial.eval x Q := fun hQ => by
    rw [show MvPolynomial.eval y _ = MvPolynomial.eval (y 0 • x) _ from congrArg (MvPolynomial.eval · _) hyEq8]
    exact eval_smul_of_homogeneous30 hQ _ _
  have hF0 : F 0 = fun a => MvPolynomial.eval x (C.euler a) := by simp [hFDef, Pair.valueFrame]
  have hShiftedInSpan : ∀ b, evalFieldCombination C.value x b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    obtain ⟨a₀, a, h1, -⟩ := ((hPL _ _ C x hxb.1).2.1 L hxb).1 b
    rw [h1]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
    simp [hFDef, hLDef, Pair.valueFrame]
  have hCoordsInSpan : ∀ b, C.valueFrame y c b ∈ Submodule.span ℂ (Set.range F) := by
    intro b
    cases b using Fin.cases with
    | zero =>
      have h : C.valueFrame y c 0 = y 0 ^ (C.k + 1) • F 0 := by
        rw [hF0]; funext a; simp [Pair.valueFrame, hHomogScaling (C.degrees.2.2 a)]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | succ j =>
      have h : C.valueFrame y c j.succ = y 0 ^ (C.e + C.k) • evalFieldCombination C.value x (c j) := by
        funext l
        simp only [Pair.valueFrame, Fin.cons_succ, evalFieldCombination, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hHomogScaling (C.degrees.2.1 i l)]; ring
      rw [h]
      exact Submodule.smul_mem _ _ (hShiftedInSpan _)
  choose A hA using fun a => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hCoordsInSpan a)
  have hB : C.valueFrame y c = fun a => ∑ b, A a b • F b := funext fun a => (hA a).symm
  have hGramEq14 : blockMinGram (C.valueFrame y c) = ‖(Matrix.of A).det‖ ^ 2 * blockMinGram F := by
    rw [hB]
    exact ((hG C.P (n + 1)).1 F).2.2 (Matrix.of A)
  have hOrientDetEq : partner_orientation_spec u.coeff y (C.valueFrame y c) = (Matrix.of A).det * (y 0 * partner_orientation_spec u.coeff x F) := by
    have h := minor_pairing_row_combination u.coeff y (Matrix.of A) F
    simp only [Matrix.of_apply] at h
    rw [hB, h]
    congr 1
    rw [← minor_pairing_smul, ← hyEq8]
  have hn : normSq2 y = ‖y 0‖ ^ 2 * normSq2 x := by
    calc normSq2 y = normSq2 (y 0 • x) := congrArg normSq2 hyEq8
      _ = _ := sq_norm_smul _ _
  obtain ⟨h1, h2⟩ := hBc q hq F rfl
  have hP : ‖partner_orientation_spec u.coeff y (C.valueFrame y c)‖ ^ 2 =
      (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * ‖partner_orientation_spec u.coeff x F‖ ^ 2 := by
    rw [hOrientDetEq, norm_mul, norm_mul]
    ring
  have hL : 0 ≤ ‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2 := by positivity
  constructor
  · calc normSq2 y * blockMinGram (C.valueFrame y c) = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (normSq2 x * blockMinGram F) := by
          rw [hn, hGramEq14]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (constC6 * (‖partner_orientation_spec u.coeff x F‖ ^ 2 * (1 + normSq2 q.1))) :=
        mul_le_mul_of_nonneg_left h1 hL
      _ = constC6 * (‖partner_orientation_spec u.coeff y (C.valueFrame y c)‖ ^ 2 * (1 + normSq2 q.1)) := by rw [hP]; ring
  · calc ‖partner_orientation_spec u.coeff y (C.valueFrame y c)‖ ^ 2 * (1 + normSq2 q.1)
        = (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (‖partner_orientation_spec u.coeff x F‖ ^ 2 * (1 + normSq2 q.1)) := by rw [hP]; ring
      _ ≤ (‖y 0‖ ^ 2 * ‖(Matrix.of A).det‖ ^ 2) * (constC6 * (normSq2 x * blockMinGram F)) := mul_le_mul_of_nonneg_left h2 hL
      _ = constC6 * (normSq2 y * blockMinGram (C.valueFrame y c)) := by rw [hn, hGramEq14]; ring

private theorem weighted_minor_bound_of_growth (hG : GramExistenceAndDeterminantChange) (hPL : PairFrameProperties) {M n e m j : ℕ} {C : Pair (M + 1) n}
    {Z : PeriodRepresentation n} (u : PeriodFrame C Z) {A B : MvPolynomial (Fin (M + 1)) ℂ} {c constC6 : ℝ}
    (hA : A.IsHomogeneous e) (hB : B.IsHomogeneous e) (hc : 0 ≤ c)
    (hBc : ∀ p ∈ Z.periodPoints2, ∀ W, W = C.valueFrame (Z.normalizedPolynomialEval u.num 1 p) (fun j => Z.normalizedPolynomialEval (u.lift j) 1 p) →
      normSq2 (Z.normalizedPolynomialEval u.num 1 p) * blockMinGram W ≤ constC6 * (‖partner_orientation_spec u.coeff (Z.normalizedPolynomialEval u.num 1 p) W‖ ^ 2 * (1 + normSq2 p.1)) ∧
      ‖partner_orientation_spec u.coeff (Z.normalizedPolynomialEval u.num 1 p) W‖ ^ 2 * (1 + normSq2 p.1) ≤ constC6 * (normSq2 (Z.normalizedPolynomialEval u.num 1 p) * blockMinGram W))
    (hcov : ∀ y ∈ C.periodPoints2, MvPolynomial.eval y B ≠ 0 → ∃ p ∈ Z.periodPoints2, y = y 0 • Z.normalizedPolynomialEval u.num 1 p)
    (hbound : ∀ p ∈ Z.periodPoints2, ‖MvPolynomial.eval (Z.normalizedPolynomialEval u.num 1 p) A‖ ^ 2 *
        normSq2 (Z.normalizedPolynomialEval u.num 1 p) ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * ‖MvPolynomial.eval (Z.normalizedPolynomialEval u.num 1 p) B‖ ^ 2 * (1 + normSq2 p.1) ^ j)
    {y : ComplexVec (M + 1)} {b : Fin n → ComplexVec C.R} (hy : C.IsPolyBasis y b) (hEvalNe44 : MvPolynomial.eval y B ≠ 0) :
    ‖MvPolynomial.eval y A‖ ^ 2 * ‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ (2 * j) *
        normSq2 y ^ (((n + 1) * (C.k + 1) + 1) * m) ≤
      c * constC6 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * (((n + 1) * (C.k + 1) + 1) * m)) *
        (normSq2 y * blockMinGram (C.valueFrame y b)) ^ j := by
  obtain ⟨q, hq, hyEq8⟩ := hcov y hy.1 hEvalNe44
  set x := Z.normalizedPolynomialEval u.num 1 q with hxDef
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hEvalAScale : MvPolynomial.eval y A = y 0 ^ e * MvPolynomial.eval x A := by
    rw [show MvPolynomial.eval y A = MvPolynomial.eval (y 0 • x) A from congrArg (MvPolynomial.eval · A) hyEq8]
    exact eval_smul_of_homogeneous30 hA _ _
  have hEvalBScale : MvPolynomial.eval y B = y 0 ^ e * MvPolynomial.eval x B := by
    rw [show MvPolynomial.eval y B = MvPolynomial.eval (y 0 • x) B from congrArg (MvPolynomial.eval · B) hyEq8]
    exact eval_smul_of_homogeneous30 hB _ _
  have hn : normSq2 y = ‖y 0‖ ^ 2 * normSq2 x := by
    calc normSq2 y = normSq2 (y 0 • x) := congrArg normSq2 hyEq8
      _ = _ := sq_norm_smul _ _
  have hb := hbound q hq
  have hpc := (minor_comparison_of_scaled_frame hG hPL u hBc hy hq hyEq8).2
  have hs : 0 ≤ ‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ 2 * (1 + normSq2 q.1) := by
    have := sq_norm_nonneg q.1
    positivity
  calc ‖MvPolynomial.eval y A‖ ^ 2 * ‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ (2 * j) * normSq2 y ^ E
      = ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ (2 * j)) *
          (‖MvPolynomial.eval x A‖ ^ 2 * normSq2 x ^ E) := by
        rw [hEvalAScale, hn, norm_mul, norm_pow]
        ring
    _ ≤ ((‖y 0‖ ^ e) ^ 2 * (‖y 0‖ ^ 2) ^ E * ‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ (2 * j)) *
          (c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + normSq2 q.1) ^ j) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) *
          (‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ 2 * (1 + normSq2 q.1)) ^ j := by
        rw [hEvalBScale, norm_mul, norm_pow, mul_pow (‖partner_orientation_spec u.coeff y (C.valueFrame y b)‖ ^ 2), ← pow_mul]
        ring
    _ ≤ c * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (constC6 * (normSq2 y * blockMinGram (C.valueFrame y b))) ^ j := by
        gcongr
    _ = c * constC6 ^ j * ‖MvPolynomial.eval y B‖ ^ 2 * ‖y 0‖ ^ (2 * E) * (normSq2 y * blockMinGram (C.valueFrame y b)) ^ j := by
        rw [mul_pow]
        ring

private theorem log_frame_bound_arithmetic {m j δ K t E κ gLog nLog sumBound6 gBound7 nBound3 sumLog a P b c q : ℝ} (hE : E = (K + 1) * m)
    (ht : t = (1 + δ) * m - j) (htNonneg7 : 0 ≤ t) (hj : 0 ≤ j) (hIndexJ : sumLog ≤ sumBound6) (hS : sumLog = a + j * P - b)
    (hP : nLog + gLog ≤ c + 2 * P + q) (hg : gLog ≤ gBound7) (hn : nLog ≤ nBound3) :
    m * ((1 + δ) * gLog - (K - δ) * nLog) - (-E * nLog + j * (c + q) - 2 * a + 2 * b + κ) ≤
      2 * sumBound6 + t * (gBound7 + nBound3) - κ := by
  subst hE ht
  linarith [mul_le_mul_of_nonneg_left hP hj, mul_le_mul_of_nonneg_left (add_le_add hg hn) htNonneg7]

set_option maxHeartbeats 400000 in
theorem extension_input : PolynomialGrowthLowerLengthStep := by
  intro hL hD hG hPL M n e m j C Z u A B δ c hA hB hm hj hcov hbound p hp hAB
  obtain ⟨constC6, hBc⟩ := u.compare
  set x := Z.normalizedPolynomialEval u.num 1 p with hxDef
  have hxb : C.IsPolyBasis x fun j => Z.normalizedPolynomialEval (u.lift j) 1 p := (u.basis p hp).2
  have hx0 : x 0 = 1 := period_frame_first_coord_eq_one u hp
  rw [map_mul] at hAB
  obtain ⟨hAx, hBx⟩ := mul_ne_zero_iff.1 hAB
  have hnx : 0 < normSq2 x := sq_norm_pos_of_ne_zero hxb.1.1
  have hgp : 0 < blockMinGram (C.valueFrame x fun j => Z.normalizedPolynomialEval (u.lift j) 1 p) := ((hG _ _).1 _).2.1.2 hxb.2
  have hnp : 0 < 1 + normSq2 p.1 := by linarith [sq_norm_nonneg p.1]
  set E := ((n + 1) * (C.k + 1) + 1) * m with hE
  have hc : 0 < c := by
    have h1 := hbound p hp
    have h2 : 0 < ‖MvPolynomial.eval x A‖ ^ 2 * normSq2 x ^ E := mul_pos (by positivity) (pow_pos hnx _)
    by_contra hc
    push Not at hc
    have : c * ‖MvPolynomial.eval x B‖ ^ 2 * (1 + normSq2 p.1) ^ j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc (by positivity)) (pow_nonneg hnp.le _)
    linarith
  have hReductionPos : 0 < constC6 := by
    have h1 := (hBc p hp _ rfl).1
    by_contra h
    push Not at h
    have : constC6 * (‖partner_orientation_spec u.coeff x (C.valueFrame x fun j => Z.normalizedPolynomialEval (u.lift j) 1 p)‖ ^ 2 * (1 + normSq2 p.1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h (mul_nonneg (by positivity) hnp.le)
    linarith [mul_pos hnx hgp]
  set κ := c * constC6 ^ j with hκ
  have hKappaPos : 0 < κ := mul_pos hc (pow_pos hReductionPos _)
  set A₁ := -(E : ℝ) * Real.log (normSq2 x) + j * (Real.log constC6 + Real.log (1 + normSq2 p.1)) -
    2 * Real.log ‖MvPolynomial.eval x A‖ + 2 * Real.log ‖MvPolynomial.eval x B‖ + Real.log κ with hA₁
  refine ⟨A₁ / m, ?_⟩
  intro X coeffPath hX hcb hXAtZero hBallSpec
  have hXNeZero : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hBallSpec z hz).1.1
  set W : ℂ → Fin (n + 1) → ComplexVec C.P := fun z => C.valueFrame (X z) (coeffPath z) with hAuxDef6
  have hW : AnalyticOnNhd ℂ W (closedBall 0 1) := fun z hz => analytic_at_value_frame2 C (hX z hz) (hcb z hz)
  have hWLinIndep : ∀ z ∈ closedBall (0 : ℂ) 1, LinearIndependent ℂ (W z) := fun z hz => (hBallSpec z hz).2
  have hXCont : ContinuousOn X (closedBall 0 1) := hX.continuousOn
  have hWContOn : ContinuousOn W (closedBall 0 1) := hW.continuousOn
  have hSphereSub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  set S : ℂ → ℂ := fun z => MvPolynomial.eval (X z) A * partner_orientation_spec u.coeff (X z) (W z) ^ j /
    (MvPolynomial.eval (X z) B * X z 0 ^ E) with hS
  have hnum : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) A * partner_orientation_spec u.coeff (X z) (W z) ^ j)
      (closedBall 0 1) := fun z hz =>
    (analyticAt_polynomial_eval (hX z hz) A).mul ((analyticAt_minor_pairing u.coeff (hX z hz) (hW z hz)).pow j)
  have hden : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) B * X z 0 ^ E) (closedBall 0 1) := fun z hz =>
    (analyticAt_polynomial_eval (hX z hz) B).mul ((analyticAt_component (hX z hz) 0).pow E)
  have hSMeromorphic : MeromorphicOn S (closedBall 0 1) := fun z hz =>
    (hnum z hz).meromorphicAt.div (hden z hz).meromorphicAt
  have hP0 := minor_comparison_of_scaled_frame hG hPL u hBc (y := X 0) (c := coeffPath 0) (hBallSpec 0 (by simp)) hp
    (by rw [hXAtZero, hx0, one_smul])
  rw [hXAtZero] at hP0
  have hg0 : 0 < blockMinGram (C.valueFrame x (coeffPath 0)) := by
    have h := ((hG _ _).1 _).2.1.2 (hBallSpec 0 (by simp)).2
    rwa [hXAtZero] at h
  have hOrientNeZero : partner_orientation_spec u.coeff x (C.valueFrame x (coeffPath 0)) ≠ 0 := by
    intro h0
    have := hP0.1
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at this
    linarith [mul_pos hnx hg0]
  have hEvalBNeZero : MvPolynomial.eval (X 0) B * X 0 0 ^ E ≠ 0 := by
    rw [hXAtZero, hx0, one_pow, mul_one]; exact hBx
  have hS0 : AnalyticAt ℂ S 0 := (hnum 0 (by simp)).div (hden 0 (by simp)) hEvalBNeZero
  have hSZeroNeZero : S 0 ≠ 0 := by
    simp only [hS, hAuxDef6, hXAtZero]
    refine div_ne_zero (mul_ne_zero hAx (pow_ne_zero _ hOrientNeZero)) ?_
    rw [hx0, one_pow, mul_one]; exact hBx
  set Φ : ℂ → ℝ := fun z => κ * (normSq2 (X z) * blockMinGram (W z)) ^ j / normSq2 (X z) ^ E with hΦ
  have hNormSqLePhi : ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ^ 2 ≤ Φ z := by
    intro z hz
    have hnz : 0 < normSq2 (X z) := sq_norm_pos_of_ne_zero (hXNeZero z hz)
    have hGramPos3 : 0 < blockMinGram (W z) := ((hG _ _).1 _).2.1.2 (hWLinIndep z hz)
    have hPhiNonneg : 0 ≤ Φ z := by positivity
    by_cases hEvalNe45 : MvPolynomial.eval (X z) B = 0
    · simp [hS, hEvalNe45, hPhiNonneg]
    obtain ⟨q, hq, hyEq8⟩ := hcov (X z) (hBallSpec z hz).1 hEvalNe45
    have hHeadNe2 : X z 0 ≠ 0 := by
      intro h0; apply hXNeZero z hz; rw [hyEq8, h0, zero_smul]
    have hBound := weighted_minor_bound_of_growth hG hPL u hA hB hc.le hBc hcov hbound (hBallSpec z hz) hEvalNe45
    have hNormSqPos : 0 < ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
      have : MvPolynomial.eval (X z) B * X z 0 ^ E ≠ 0 := mul_ne_zero hEvalNe45 (pow_ne_zero _ hHeadNe2)
      positivity
    simp only [hS, hΦ, norm_div, div_pow]
    rw [div_le_div_iff₀ hNormSqPos (pow_pos hnz _)]
    calc ‖MvPolynomial.eval (X z) A * partner_orientation_spec u.coeff (X z) (W z) ^ j‖ ^ 2 * normSq2 (X z) ^ E
        = ‖MvPolynomial.eval (X z) A‖ ^ 2 * ‖partner_orientation_spec u.coeff (X z) (W z)‖ ^ (2 * j) * normSq2 (X z) ^ E := by
          rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm j 2]
      _ ≤ c * constC6 ^ j * ‖MvPolynomial.eval (X z) B‖ ^ 2 * ‖X z 0‖ ^ (2 * E) * (normSq2 (X z) * blockMinGram (W z)) ^ j := hBound
      _ = κ * (normSq2 (X z) * blockMinGram (W z)) ^ j * ‖MvPolynomial.eval (X z) B * X z 0 ^ E‖ ^ 2 := by
          rw [hκ, norm_mul, norm_pow]; ring
  set logNormS : ℂ → ℝ := fun z => Real.log ‖S z‖ with hLogLeS
  set logGram : ℂ → ℝ := fun z => Real.log (blockMinGram (W z)) with hIndexDef
  set logNormX : ℂ → ℝ := fun z => Real.log (normSq2 (X z)) with hLogDef4
  have hLogBound : ∀ z ∈ closedBall (0 : ℂ) 1, S z ≠ 0 →
      2 * logNormS z ≤ Real.log κ + j * (logNormX z + logGram z) - E * logNormX z := by
    intro z hz hSNe3
    have hnz : 0 < normSq2 (X z) := sq_norm_pos_of_ne_zero (hXNeZero z hz)
    have hGramPos3 : 0 < blockMinGram (W z) := ((hG _ _).1 _).2.1.2 (hWLinIndep z hz)
    have h1 := Real.log_le_log (by positivity) (hNormSqLePhi z hz)
    rw [Real.log_pow, hΦ, Real.log_div (by positivity) (by positivity), Real.log_mul hKappaPos.ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul hnz.ne' hGramPos3.ne'] at h1
    simp only [hLogLeS, hLogDef4, hIndexDef]
    push_cast at h1 ⊢
    linarith
  have hLogGramCont : ContinuousOn logGram (closedBall 0 1) := fun z hz =>
    (continuous_gram_det.continuousAt.comp_continuousWithinAt (hWContOn z hz)).log
      (((hG _ _).1 _).2.1.2 (hWLinIndep z hz)).ne'
  have hLogNormXCont : ContinuousOn logNormX (closedBall 0 1) := fun z hz =>
    (continuous_sq_norm.continuousAt.comp_continuousWithinAt (hXCont z hz)).log (sq_norm_pos_of_ne_zero (hXNeZero z hz)).ne'
  have hLogGramInteg : CircleIntegrable logGram 0 1 := (hLogGramCont.mono hSphereSub).circleIntegrable zero_le_one
  have hLogNormXInteg : CircleIntegrable logNormX 0 1 := (hLogNormXCont.mono hSphereSub).circleIntegrable zero_le_one
  have hLogNormSInteg : CircleIntegrable logNormS 0 1 :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => hSMeromorphic z (hSphereSub (by simpa using hz))
  set K : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) with hK
  have hProjEq : (fun z => C.weightedLogGramPotential δ 0 (X z) (coeffPath z)) = fun z => (1 + δ) * logGram z - (K - δ) * logNormX z := by
    funext z; simp [Pair.weightedLogGramPotential, hIndexDef, hLogDef4, hAuxDef6, hK]
  have hProjInteg : CircleIntegrable (fun z => C.weightedLogGramPotential δ 0 (X z) (coeffPath z)) 0 1 := by
    rw [hProjEq]
    exact (ContinuousOn.sub (continuousOn_const.mul hLogGramCont) (continuousOn_const.mul hLogNormXCont)).mono hSphereSub
      |>.circleIntegrable zero_le_one
  set t : ℝ := (1 + δ) * m - j with ht
  have htNonneg7 : 0 ≤ t := by rw [ht]; linarith
  have hMPos : (0 : ℝ) < m := by exact_mod_cast hm
  have hECast : (E : ℝ) = (K + 1) * m := by simp only [hE, hK]; push_cast; ring
  set R : ℂ → ℝ := fun z => (2 * logNormS z + t * (logGram z + logNormX z) - Real.log κ) / m with hR
  have iR : CircleIntegrable R 0 1 := by
    have a1 : IntervalIntegrable (fun θ => logNormS (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hLogNormSInteg
    have a2 : IntervalIntegrable (fun θ => logGram (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hLogGramInteg
    have a3 : IntervalIntegrable (fun θ => logNormX (circleMap 0 1 θ)) volume 0 (2 * Real.pi) := hLogNormXInteg
    exact (((a1.const_mul 2).add ((a2.add a3).const_mul t)).sub intervalIntegrable_const).div_const m
  have hRLeProj : ∀ᶠ z in codiscreteWithin (sphere (0 : ℂ) 1), R z ≤ C.weightedLogGramPotential δ 0 (X z) (coeffPath z) := by
    have hH : AnalyticOnNhd ℂ (fun z => MvPolynomial.eval (X z) (A * B)) (closedBall 0 1) := fun z hz =>
      analyticAt_polynomial_eval (hX z hz) _
    have hEvalABNeZero : MvPolynomial.eval (X 0) (A * B) ≠ 0 := by rw [hXAtZero, map_mul]; exact mul_ne_zero hAx hBx
    filter_upwards [eventually_ne_zero_on_unit_circle hH hEvalABNeZero, self_mem_codiscreteWithin (sphere (0 : ℂ) 1)] with z hz hzs
    have hzb : z ∈ closedBall (0 : ℂ) 1 := hSphereSub hzs
    rw [map_mul] at hz
    obtain ⟨hEvalANeZero, hEvalNe45⟩ := mul_ne_zero_iff.1 hz
    obtain ⟨q, hq, hyEq8⟩ := hcov (X z) (hBallSpec z hzb).1 hEvalNe45
    have hHeadNe2 : X z 0 ≠ 0 := by
      intro h0; apply hXNeZero z hzb; rw [hyEq8, h0, zero_smul]
    have hPz : partner_orientation_spec u.coeff (X z) (W z) ≠ 0 := by
      have hc1 := (minor_comparison_of_scaled_frame hG hPL u hBc (hBallSpec z hzb) hq hyEq8).1
      intro h0
      rw [show W z = C.valueFrame (X z) (coeffPath z) from rfl] at h0
      rw [h0, norm_zero, zero_pow two_ne_zero, zero_mul, mul_zero] at hc1
      linarith [mul_pos (sq_norm_pos_of_ne_zero (hXNeZero z hzb)) (((hG _ _).1 _).2.1.2 (hWLinIndep z hzb))]
    have hSNe3 : S z ≠ 0 :=
      div_ne_zero (mul_ne_zero hEvalANeZero (pow_ne_zero _ hPz)) (mul_ne_zero hEvalNe45 (pow_ne_zero _ hHeadNe2))
    have h1 := hLogBound z hzb hSNe3
    have h2 : C.weightedLogGramPotential δ 0 (X z) (coeffPath z) = (1 + δ) * logGram z - (K - δ) * logNormX z := congrFun hProjEq z
    rw [h2, hR, div_le_iff₀ hMPos]
    rw [hECast] at h1
    linarith
  have hJensen := circleAverage_mono_codiscrete iR hProjInteg hRLeProj
  have hR' : Real.circleAverage R 0 1 = (2 * Real.circleAverage logNormS 0 1 +
      t * (Real.circleAverage logGram 0 1 + Real.circleAverage logNormX 0 1) - Real.log κ) / m :=
    circle_average_affine_combination_div hLogNormSInteg hLogGramInteg hLogNormXInteg 2 t (Real.log κ) m
  have hnc : ContinuousOn (fun z => normSq2 (X z)) (closedBall 0 1) := continuous_sq_norm.comp_continuousOn hXCont
  have hGramCont : ContinuousOn (fun z => blockMinGram (W z)) (closedBall 0 1) := continuous_gram_det.comp_continuousOn hWContOn
  have hPhiCont : ContinuousOn Φ (closedBall 0 1) :=
    (continuousOn_const.mul ((hnc.mul hGramCont).pow j)).div (hnc.pow E) fun z hz =>
      pow_ne_zero _ (sq_norm_pos_of_ne_zero (hXNeZero z hz)).ne'
  obtain ⟨K', hK'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hPhiCont
  have hSBounded : ∃ K, ∀ z ∈ closedBall (0 : ℂ) 1, ‖S z‖ ≤ K := by
    refine ⟨max 1 K', fun z hz => ?_⟩
    by_cases h1 : ‖S z‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · have h2 := hNormSqLePhi z hz
      have h3 := (Real.le_norm_self (Φ z)).trans (hK' z hz)
      nlinarith [le_max_right 1 K']
  have hIndexJ : Real.log ‖S 0‖ ≤ Real.circleAverage logNormS 0 1 := log_norm_zero_le_circleAverage hSMeromorphic hS0 hSZeroNeZero hSBounded
  have hLogNormXSubmean : logNormX 0 ≤ Real.circleAverage logNormX 0 1 := log_sq_norm_le_circle_average hL hD hG hX hXNeZero
  have hLogGramSubmean : logGram 0 ≤ Real.circleAverage logGram 0 1 := log_gram_det_le_circle_average hL hD hG hW hWLinIndep
  have hLogNormXZero : logNormX 0 = Real.log (normSq2 x) := by simp only [hLogDef4, hXAtZero]
  have hLogNormSZero : Real.log ‖S 0‖ = Real.log ‖MvPolynomial.eval x A‖ +
      j * Real.log ‖partner_orientation_spec u.coeff x (C.valueFrame x (coeffPath 0))‖ - Real.log ‖MvPolynomial.eval x B‖ := by
    have hSZeroEq : S 0 = MvPolynomial.eval x A * partner_orientation_spec u.coeff x (C.valueFrame x (coeffPath 0)) ^ j / MvPolynomial.eval x B := by
      simp only [hS, hAuxDef6, hXAtZero, hx0, one_pow, mul_one]
    have hNormEvalANeZero : ‖MvPolynomial.eval x A‖ ≠ 0 := norm_ne_zero_iff.2 hAx
    have hB0 : ‖MvPolynomial.eval x B‖ ≠ 0 := norm_ne_zero_iff.2 hBx
    have hNormOrientPowNe : ‖partner_orientation_spec u.coeff x (C.valueFrame x (coeffPath 0))‖ ^ j ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hOrientNeZero)
    rw [hSZeroEq, norm_div, norm_mul, norm_pow, Real.log_div (mul_ne_zero hNormEvalANeZero hNormOrientPowNe) hB0, Real.log_mul hNormEvalANeZero hNormOrientPowNe,
      Real.log_pow]
  have hLogSumLe : Real.log (normSq2 x) + Real.log (blockMinGram (C.valueFrame x (coeffPath 0))) ≤
      Real.log constC6 + 2 * Real.log ‖partner_orientation_spec u.coeff x (C.valueFrame x (coeffPath 0))‖ + Real.log (1 + normSq2 p.1) := by
    have h1 := Real.log_le_log (mul_pos hnx hg0) hP0.1
    rw [Real.log_mul hnx.ne' hg0.ne', Real.log_mul hReductionPos.ne' (by positivity),
      Real.log_mul (by positivity) hnp.ne', Real.log_pow] at h1
    push_cast at h1
    linarith
  have hLogGramZero : logGram 0 = Real.log (blockMinGram (C.valueFrame x (coeffPath 0))) := by simp only [hIndexDef, hAuxDef6, hXAtZero]
  have hProjZero : C.weightedLogGramPotential δ 0 x (coeffPath 0) = (1 + δ) * logGram 0 - (K - δ) * logNormX 0 := by
    rw [← hXAtZero]; exact congrFun hProjEq 0
  have key : m * ((1 + δ) * logGram 0 - (K - δ) * logNormX 0) - A₁ ≤
      2 * Real.circleAverage logNormS 0 1 + t * (Real.circleAverage logGram 0 1 + Real.circleAverage logNormX 0 1) -
        Real.log κ := by
    rw [hA₁, ← hLogNormXZero]
    rw [← hLogNormXZero, ← hLogGramZero] at hLogSumLe
    exact log_frame_bound_arithmetic hECast ht htNonneg7 (Nat.cast_nonneg j) hIndexJ hLogNormSZero hLogSumLe hLogGramSubmean hLogNormXSubmean
  rw [hProjZero]
  calc (1 + δ) * logGram 0 - (K - δ) * logNormX 0 - A₁ / m
      = (m * ((1 + δ) * logGram 0 - (K - δ) * logNormX 0) - A₁) / m := by
        rw [sub_div, mul_div_cancel_left₀ _ hMPos.ne']
    _ ≤ (2 * Real.circleAverage logNormS 0 1 + t * (Real.circleAverage logGram 0 1 + Real.circleAverage logNormX 0 1) -
        Real.log κ) / m := div_le_div_of_nonneg_right key hMPos.le
    _ = Real.circleAverage R 0 1 := hR'.symm
    _ ≤ _ := hJensen

end ArithmeticCore.Hyperbolic2.Log2
