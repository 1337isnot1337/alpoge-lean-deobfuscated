/- Reading edition
Proves the Taylor series at zero respects sums, differences, products, powers, constants,
identity and derivatives of analytic functions, and that polynomial relations among series
hold for the functions near zero.
-/

module
public import P.AdditionalResults.S.SinglePublicImportForwarder

@[expose] public section

namespace ArithmeticResults

open PowerSeries Complex Filter Topology

private theorem coeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    coeff n (taylorSeries2 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [taylorSeries2, coeff_mk]

private theorem taylorSeries_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s + g s) = taylorSeries2 f + taylorSeries2 g := by
  ext n
  rw [map_add, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

private theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s - g s) = taylorSeries2 f - taylorSeries2 g := by
  ext n
  rw [map_sub, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

private theorem taylorSeries_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s * g s) = taylorSeries2 f * taylorSeries2 g := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_taylorSeries, coeff_taylorSeries]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

private theorem taylor_series_const (c : ℂ) : taylorSeries2 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_id : taylorSeries2 (fun s ↦ s) = X := by
  ext n
  rw [coeff_taylorSeries, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

private theorem taylor_series_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorSeries2 (fun s ↦ f s ^ n) = taylorSeries2 f ^ n := by
  induction n with
  | zero => simpa using taylor_series_const 1
  | succ n ih =>
    simp only [pow_succ]
    rw [taylorSeries_mul (by fun_prop) hf, ih]

private theorem taylor_series_deriv (f : ℂ → ℂ) :
    taylorSeries2 (deriv f) = d⁄dX (taylorSeries2 f) := by
  ext n
  rw [coeff_derivative, coeff_taylorSeries, coeff_taylorSeries, ← iteratedDeriv_succ',
    Nat.factorial_succ]
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

private theorem taylor_series_eq_zero_of_eventually_zero {f : ℂ → ℂ} (h : f =ᶠ[𝓝 0] 0) :
    taylorSeries2 f = 0 := by
  ext n
  rw [coeff_taylorSeries, h.iteratedDeriv_eq n, map_zero]
  simp [show (0 : ℂ → ℂ) = fun _ ↦ 0 from rfl]

private theorem eventually_zero_of_taylor_series_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : taylorSeries2 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_taylorSeries, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

theorem taylor_series_solves_local_relation {j₀ u : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0) (h0 : ψ 0 = 0)
    (h1 : deriv ψ 0 = u) (hEventuallyZero7 : ∀ᶠ s in 𝓝 0, adaptedLiftDifferentialResidual j₀ ψ s = 0) :
    IsNormalizedSchwarzianSolution j₀ u (taylorSeries2 ψ) := by
  have d1 : AnalyticAt ℂ (deriv ψ) 0 := hψ.deriv
  have d2 : AnalyticAt ℂ (deriv (deriv ψ)) 0 := d1.deriv
  have d3 : AnalyticAt ℂ (deriv (deriv (deriv ψ))) 0 := d2.deriv
  have hT : taylorSeries2 (adaptedLiftDifferentialResidual j₀ ψ) = 0 := taylor_series_eq_zero_of_eventually_zero hEventuallyZero7
  refine ⟨?_, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorSeries]
    simp [h0]
  · rw [coeff_taylorSeries]
    simp [h1]
  · intro x y hx hy
    subst hx hy
    rw [← sub_eq_zero, ← hT]
    symm
    change taylorSeries2 (fun s ↦ adaptedLiftDifferentialResidual j₀ ψ s) = _
    simp only [adaptedLiftDifferentialResidual]
    repeat (first | rw [taylor_series_sub] | rw [taylorSeries_add] | rw [taylorSeries_mul] |
      rw [taylor_series_pow] | rw [taylor_series_const] | rw [taylor_series_id] |
      rw [taylor_series_deriv])
    all_goals try fun_prop
    simp only [map_ofNat]

private theorem analytic_and_taylor_eval_mvPolynomial {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    (A : MvPolynomial (Fin 2) ℂ) :
    AnalyticAt ℂ (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) 0 ∧
      taylorSeries2 (fun s ↦ MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A) =
        MvPolynomial.aeval ![C j₀ + X, C j₀ + taylorSeries2 ψ] A := by
  induction A using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, MvPolynomial.aeval_C]
    exact ⟨analyticAt_const, by rw [taylor_series_const]; rfl⟩
  | add p q hp hq =>
    simp only [map_add]
    exact ⟨hp.1.add hq.1, by rw [taylorSeries_add hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_X]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hx : taylorSeries2 (fun s ↦ j₀ + s) = C j₀ + X :=
        (taylorSeries_add analyticAt_const analyticAt_id).trans
          (by rw [taylor_series_const]; exact congrArg (C j₀ + ·) taylor_series_id)
      rw [taylorSeries_mul hp.1 (by fun_prop), hp.2, hx]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ⟨hp.1.mul (by fun_prop), ?_⟩
      have hy : taylorSeries2 (fun s ↦ j₀ + ψ s) = C j₀ + taylorSeries2 ψ :=
        (taylorSeries_add analyticAt_const hψ).trans (by rw [taylor_series_const])
      rw [taylorSeries_mul hp.1 (by fun_prop), hp.2, hy]

theorem eventually_eval_zero_of_aeval_taylor {j₀ : ℂ} {ψ : ℂ → ℂ} (hψ : AnalyticAt ℂ ψ 0)
    {A : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.aeval ![C j₀ + X, C j₀ + taylorSeries2 ψ] A = 0) :
    ∀ᶠ s in 𝓝 0, MvPolynomial.eval ![j₀ + s, j₀ + ψ s] A = 0 := by
  obtain ⟨ha, ht⟩ := analytic_and_taylor_eval_mvPolynomial (j₀ := j₀) hψ A
  exact eventually_zero_of_taylor_series_eq_zero ha (ht.trans h)

end ArithmeticResults
