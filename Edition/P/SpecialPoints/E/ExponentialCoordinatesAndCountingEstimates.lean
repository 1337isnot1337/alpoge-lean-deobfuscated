/- Reading edition
Proves positivity and monotonicity estimates, combines counting bounds over finite unions,
and establishes analyticity, injective differential, and growth bounds for exponential
coordinates.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.P.PuncturedPolydiscAndPolynomialCalculus
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.B.BoundedAlgebraicInterface
import P.PureShimura.S.StructureConstantAdjointAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.FrameCountingBounds
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : Datum2} {a b r q m M R R' : ℕ}

theorem real_quadratic_form_nonneg {y : Vec2 D.n ℝ} (h : y ∈ D.X) (x : Vec2 D.n ℝ) : 0 ≤ x ⬝ᵥ D.twistedKillingForm y *ᵥ x :=
  (connectedComponentIn_subset _ _ h).2.posSemidef.dotProduct_mulVec_nonneg x
theorem complex_quadratic_form_nonneg {y : Vec2 D.n ℝ} (h : y ∈ D.X) (e : Vec2 D.n ℂ) : 0 ≤ supportFiltration D y e :=
  (add_nonneg (real_quadratic_form_nonneg h fun i => (e i).re) (real_quadratic_form_nonneg h fun i => (e i).im)).trans_eq (by
    simp [supportFiltration, dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib])
theorem geometric_point_mono (h : ActionDatum D b) (l : b ≤ R) : ActionDatum D R where
  scaleChain := ⟨le_trans h.scaleChain.1 l, h.scaleChain.2.1.trans l, fun i j k => (h.scaleChain.2.2 i j k).trans (Nat.cast_le.2 l)⟩
  exists_scalar_of_commute β z ρ u n t v x := by
    have p : ‖t - z‖ < ρ := mem_ball_iff_norm.1 v
    have k : (ρ / (ρ - ‖t - z‖)) ^ b ≤ (ρ / (ρ - ‖t - z‖)) ^ R :=
      pow_le_pow_right₀ ((one_le_div (sub_pos.2 p)).2 (sub_le_self _ (norm_nonneg _))) l
    exact (h.exists_scalar_of_commute β z ρ u n t v x).imp
      (·.trans (mul_le_mul_of_nonneg_right k (real_quadratic_form_nonneg (u (Metric.mem_ball_self ((norm_nonneg _).trans_lt p))) x)))
      (·.trans (mul_le_mul_of_nonneg_right k (real_quadratic_form_nonneg (u v) x)))
  exists_supported_translate_relation y u y₁ v e := (h.exists_supported_translate_relation y u y₁ v e).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (complex_quadratic_form_nonneg u _))
theorem rational_family_bound_mono {N : Fin a → Vec2 D.n ℚ} (h : BoundedNilpotentFamily R N) (l : R ≤ R') : BoundedNilpotentFamily R' N :=
  ⟨h.1.trans l, fun i j => AlgebraicHeight.alg_bound_mono (h.2.1 i j) l, h.2.2⟩
theorem integral_matrix_bound_mono {n : ℕ} {γ : IntGL n} (h : CellAssignment R γ) (l : R ≤ R') : CellAssignment R' γ := fun i j =>
  (h i j).imp (·.trans (Nat.cast_le.2 l)) (·.trans (Nat.cast_le.2 l))
theorem change_of_basis_antitone {P : IntGL D.n} {c c' : ℝ} {y : Vec2 D.n ℝ} (h : D.IntegralChangeOfBasis P c y) (l : c' ≤ c) : D.IntegralChangeOfBasis P c' y :=
  ⟨h.1, h.2.imp fun _ w => ⟨w.1, w.2.1, fun i j => (mul_le_mul_of_nonneg_right l (abs_nonneg _)).trans (w.2.2.1 i j), fun v =>
    (mul_le_mul_of_nonneg_right l (Finset.sum_nonneg fun i _ => mul_nonneg (w.2.1 i).le (sq_nonneg _))).trans (w.2.2.2 v)⟩⟩
theorem e2_sub_one_cube_zero {N : Vec2 D.n ℚ} (h : ad D.L ℚ N * ad D.L ℚ N * ad D.L ℚ N = 0) : (D.e2 (permutationTags (countable_algebraicClosure_rat N)) - 1) ^ 3 = 0 := by
  have e : ad D.L ℂ (permutationTags (countable_algebraicClosure_rat N)) = (Rat.castHom ℂ).mapMatrix (ad D.L ℚ N) := by
    ext i j; simp [ad, permutationTags, countable_algebraicClosure_rat, Matrix.sum_apply]
  have z : ad D.L ℂ (permutationTags (countable_algebraicClosure_rat N)) ^ 3 = 0 := by rw [e, ← map_pow, pow_three', h, map_zero]
  rw [Datum2.e2]
  generalize ad D.L ℂ (permutationTags (countable_algebraicClosure_rat N)) = U at z
  rw [show 1 + U + (2 : ℂ)⁻¹ • U ^ 2 - 1 = U * (1 + (2 : ℂ)⁻¹ • U) by rw [mul_add, mul_one, mul_smul_comm, sq]; abel,
    ((Commute.one_right U).add_right ((Commute.refl U).smul_right _)).mul_pow, z, zero_mul]

section
variable {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} {c c' : ℕ → ℕ → ℕ}
theorem counting_bound_of_subset {𝔉 SubPred : Vec2 D.n ℝ → Prop} (h : PureShimuraBounds2.F.countingYieldsCurve D θ 𝔉 c) (u : ∀ y, SubPred y → 𝔉 y) (l : ∀ δ e, c δ e ≤ c' δ e) :
    PureShimuraBounds2.F.countingYieldsCurve D θ SubPred c' := fun δ e W e0 w T S v t s k =>
  h δ e W e0 w T S v t (fun p x => ⟨(s p x).1, u _ (s p x).2.1, (s p x).2.2⟩)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l δ e)) (Real.rpow_nonneg (zero_le_one.trans t) _)).trans_lt k)
theorem counting_bound_finite_union {ι : Type} [Fintype ι] {𝔉 : ι → Vec2 D.n ℝ → Prop} (h : ∀ i, PureShimuraBounds2.F.countingYieldsCurve D θ (𝔉 i) c) (k : Fintype.card ι ≤ R) :
    PureShimuraBounds2.F.countingYieldsCurve D θ (fun y => ∃ i, 𝔉 i y) fun δ e => R * c δ e := by
  classical
  intro δ e W e0 w T S v t s lt
  obtain ⟨i, hi⟩ : ∃ i, c δ e * T ^ (1 / (e : ℝ)) < (S.filter (𝔉 i)).card := by
    by_contra! n
    have h1 : S.card ≤ ∑ i, (S.filter (𝔉 i)).card := (Finset.card_le_card fun p x => (s p x).2.1.elim fun i z =>
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_filter.2 ⟨x, z⟩⟩).trans Finset.card_biUnion_le
    have h2 : (S.card : ℝ) ≤ ∑ _i : ι, c δ e * T ^ (1 / (e : ℝ)) :=
      (Nat.cast_le.2 h1).trans ((Nat.cast_sum _ _).trans_le (Finset.sum_le_sum fun i _ => n i))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at h2
    refine lt.not_ge (h2.trans ?_)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 k) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (zero_le_one.trans t) _))
  obtain ⟨p, x, p', x', z⟩ := h i δ e W e0 w T _ v t
    (fun p x => let ⟨x, z⟩ := Finset.mem_filter.1 x; ⟨(s p x).1, z, (s p x).2.2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 x).1, p', (Finset.mem_filter.1 x').1, z⟩
theorem counting_bound_empty : PureShimuraBounds2.F.countingYieldsCurve D θ (fun _ => False) c :=
  counting_bound_of_subset (counting_bound_finite_union (R := 1) (c := c) (ι := Empty) (𝔉 := fun _ _ => False) (·.elim) (by simp)) (fun _ => False.elim) fun _ _ => (one_mul _).le
end

theorem tower_mono8 (k : ℕ) (l : a ≤ b) : slotDegree k a ≤ slotDegree k b := k.rec l fun _ => Nat.pow_le_pow_right two_pos
theorem tower_mono_height2 {j k : ℕ} (l : j ≤ k) : slotDegree j a ≤ slotDegree k a := monotone_nat_of_le_succ (f := (slotDegree · a)) (fun _ => Nat.lt_two_pow_self.le) l
theorem mul_le_tower_add_two {k : ℕ} (u : a ≤ slotDegree k R) (v : b ≤ slotDegree k R) : a * b ≤ slotDegree (k + 2) R :=
  (Nat.mul_le_mul (u.trans Nat.lt_two_pow_self.le) (v.trans Nat.lt_two_pow_self.le)).trans ((pow_add _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos ((two_mul _).ge.trans (Nat.mul_le_pow (by decide) _))))
theorem tensor_pow_add_le_exp {B C : ℕ} {u v σ : ℝ} (u0 : 0 ≤ u) (v0 : 0 ≤ v) (s0 : 0 ≤ σ) (hBOne : 1 ≤ B) (hu : u ≤ B * Real.exp (B * σ))
    (hWitness : v ≤ B * Real.exp (B * σ)) (h : (b * (3 * B)) ^ b ≤ C) (h' : b * B ≤ C) : scale2 b (u + v) ≤ C * Real.exp (C * σ) := by
  have o : 1 ≤ B * Real.exp (B * σ) := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 hBOne) (Real.one_le_exp (by positivity))
  calc scale2 b (u + v) ≤ (b * (3 * (B * Real.exp (B * σ)))) ^ b :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) b.cast_nonneg) b
    _ = ((b * (3 * B)) ^ b : ℕ) * Real.exp ((b * B : ℕ) * σ) := by
        push_cast; rw [mul_assoc (b : ℝ) B σ, Real.exp_nat_mul (B * σ) b, ← mul_pow]; congr 1; ring
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 h) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h') s0)) (Real.exp_pos _).le
        C.cast_nonneg

theorem zilber_pink_main : shiftedUpperHalfSpace (3 / 4) a ⊆ shiftedUpperHalfSpace 1 a := fun _ h j => lt_trans (by norm_num) (h j)
theorem mem_chart_domain : BoundedWittIndex a ⊆ shiftedUpperHalfSpace (3 / 4) a := fun _ h j => lt_trans (by norm_num) (h j).2
theorem norm_exp_two_pi_I (z : V a) (j : Fin a) : ‖hIdem4 z j‖ = Real.exp (-(2 * π) * (z j).im) := by rw [hIdem4, norm_exp]; simp
theorem exp_two_pi_mem_chart {z : V a} (h : z ∈ shiftedUpperHalfSpace (3 / 4) a) : hIdem4 z ∈ isChartPlace 900 a := fun j => ⟨exp_ne_zero _, by
  rw [norm_exp_two_pi_I]
  have hExpSixEq : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  have : Real.exp 1 ^ 6 ≤ 3 ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 6
  refine (Real.exp_le_exp.2 (show _ ≤ (6 : ℝ) by nlinarith [h j, Real.pi_le_four, Real.pi_pos])).trans_lt ?_
  linarith⟩
theorem exp_two_pi_I_maps_to_chart : Set.MapsTo hIdem4 (shiftedUpperHalfSpace (3 / 4) a) (isChartPlace 1000 a) := fun _ h => puncturedPolydisc_mono (by norm_num) (exp_two_pi_mem_chart h)
theorem exists_bounded_real_part_log {x : V a} (h : x ∈ Support2 a) : ∃ z : V a, (∀ j, |(z j).re| < 1 ∧ 0 ≤ (z j).im) ∧ hIdem4 z = x := by
  have p := Real.pi_pos
  refine ⟨fun j => ⟨arg (x j) / (2 * π), -Real.log ‖x j‖ / (2 * π)⟩, fun j => ⟨?_, ?_⟩, funext fun j => ?_⟩
  · show |arg (x j) / (2 * π)| < 1
    rw [abs_div, abs_of_pos Real.two_pi_pos, div_lt_one Real.two_pi_pos]
    linarith [abs_arg_le_pi (x j)]
  · exact div_nonneg (neg_nonneg.2 (Real.log_nonpos (norm_nonneg _) (h j).2)) Real.two_pi_pos.le
  · refine Eq.trans (congrArg exp (Complex.ext ?_ ?_)) (exp_log (h j).1)
    · simp [log_re]; field_simp
    · simp [log_im]; field_simp
def expTwoPiIDeriv (z : V a) : V a →L[ℂ] V a := .pi fun j => hIdem4 z j • (2 * π * I : ℂ) • .proj j
theorem has_fderiv_exp_two_pi_I (z : V a) : HasFDerivAt hIdem4 (expTwoPiIDeriv z) z := hasFDerivAt_pi.2 fun j => ((hasFDerivAt_apply j z).const_mul (2 * π * I : ℂ)).cexp
theorem analytic_at_exp_two_pi_I (z : V a) : AnalyticAt ℂ hIdem4 z := analyticAt_pi_iff.2 fun j =>
  (analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt z)).cexp'
theorem exp_two_pi_I_deriv_single (z : V a) (j : Fin a) : expTwoPiIDeriv z (Pi.single j 1) = (2 * π * I * hIdem4 z j) • Pi.single j 1 := funext fun i => by
  rcases eq_or_ne i j with rfl | h
  · simp [expTwoPiIDeriv, mul_comm]
  · simp [expTwoPiIDeriv, h]
theorem exp_two_pi_I_deriv_injective (z : V a) : Function.Injective (expTwoPiIDeriv z) := fun _ _ h => funext fun j =>
  mul_left_cancel₀ two_pi_I_ne_zero (mul_left_cancel₀ (exp_ne_zero _) (congrFun h j))
theorem preimage_basic_open_iff_ev_ne_zero {φ : V a → V r} {z : V a} (d : DifferentiableAt ℂ φ (hIdem4 z)) (i : Function.Injective (fderiv ℂ φ (hIdem4 z))) (v : V r) :
    ∀ᶠ w in 𝓝[≠] z, φ (hIdem4 w) ≠ v :=
  (d.hasFDerivAt.comp z (has_fderiv_exp_two_pi_I z)).eventually_ne
    ((((fderiv ℂ φ (hIdem4 z)).comp (expTwoPiIDeriv z)).toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 (i.comp (exp_two_pi_I_deriv_injective z)))).imp fun _ h => h.2)
theorem im_add_one_nonneg {z : V a} (u : z ∈ shiftedUpperHalfSpace (3 / 4) a) (j : Fin a) : 0 ≤ (z j).im + 1 := by linarith [u j]
theorem le_exp_sum_of_mul_prod_norm_le {z : V a} (u : z ∈ shiftedUpperHalfSpace (3 / 4) a) {x : ℝ} (h : x * ∏ j, ‖hIdem4 z j‖ ^ R ≤ R') (l : R' ≤ b) (l' : 8 * R ≤ b) :
    x ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  simp only [norm_exp_two_pi_I, ← Real.exp_nat_mul, ← Real.exp_sum] at h
  rw [← le_mul_inv_iff₀ (Real.exp_pos _), ← Real.exp_neg] at h
  refine h.trans (mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le b.cast_nonneg)
  rw [← Finset.sum_neg_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') (im_add_one_nonneg u j))
  have : 2 * π * (z j).im ≤ 8 * ((z j).im + 1) := by nlinarith [im_add_one_nonneg u j, Real.pi_le_four, Real.pi_pos]
  have := mul_le_mul_of_nonneg_left this (R.cast_nonneg (α := ℝ))
  push_cast; linarith
theorem polynomial_norm_le_exp {z : V a} (u : z ∈ shiftedUpperHalfSpace (3 / 4) a) (v : ∀ j, |(z j).re| ≤ 1) (l : R * 3 ^ R ≤ b) (l' : R ≤ b) :
    R * (1 + ‖z‖) ^ R ≤ b * Real.exp (b * ∑ j, ((z j).im + 1)) := by
  have s0 : 0 ≤ ∑ j, ((z j).im + 1) := Finset.sum_nonneg fun j _ => im_add_one_nonneg u j
  have n : ‖z‖ ≤ 2 + ∑ j, ((z j).im + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
    have := Finset.single_le_sum (f := fun j => (z j).im + 1) (fun j _ => im_add_one_nonneg u j) (Finset.mem_univ j)
    have : |(z j).im| ≤ (z j).im + 2 := abs_le.2 ⟨by linarith [u j], by linarith⟩
    linarith [norm_le_abs_re_add_abs_im (z j), v j]
  generalize ∑ j, ((z j).im + 1) = σ at s0 n
  calc R * (1 + ‖z‖) ^ R ≤ R * (3 * Real.exp σ) ^ R :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp σ]) R) R.cast_nonneg
    _ = (R * 3 ^ R : ℕ) * Real.exp (R * σ) := by push_cast; rw [Real.exp_nat_mul, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul (Nat.cast_le.2 l) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l') s0)) (Real.exp_pos _).le
        b.cast_nonneg

theorem analytic_comp_of_chart_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : FunctionalTranscendence.ThetaCoordinateChange D) {y : E → Vec2 D.n ℝ} {z : E} {f : Vec2 D.n ℝ → ℂ}
    (u : ∀ᶠ w in 𝓝 z, y w ∈ D.X) (n : AnalyticAt ℂ (fun w => D.co D.y₀ (y w)) z) (h : scaleFactor5.isChartAnalyticAt D f (y z)) :
    AnalyticAt ℂ (fun w => f (y w)) z := by
  obtain ⟨φ, p, k⟩ := h
  obtain ⟨L, hL⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  have e : ∀ x ∈ D.X, L (D.co D.y₀ x) = c.cd x := fun x v => (congrArg L (c.bij.2 x v).2.2).symm.trans (LinearMap.congr_fun hL (c.cd x))
  have t : ContinuousAt y z := by
    refine ContinuousAt.congr (f := fun w => c.pt (L (D.co D.y₀ (y w)))) ?_ (u.mono fun w v => (congrArg c.pt (e _ v)).trans (c.bij.2 _ v).2.1)
    refine ContinuousAt.comp' (g := c.pt) (f := fun w => L (D.co D.y₀ (y w))) ?_
      (ContinuousAt.comp' (g := L) L.continuous_of_finiteDimensional.continuousAt n.continuousAt)
    exact (c.hAnalytic2.1 _ ((e _ u.self_of_nhds).symm ▸ (c.bij.2 _ u.self_of_nhds).1)).continuousAt
  exact (AnalyticAt.comp (f := fun w => D.co D.y₀ (y w)) p n).congr (((tendsto_nhdsWithin_iff.2 ⟨t, u⟩).eventually k).mono fun w v => v.symm)

end PureShimuraBounds2.HeightSizeComparisons.FrameCountingBounds
