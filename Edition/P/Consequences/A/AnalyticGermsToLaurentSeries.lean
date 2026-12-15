/- Reading edition
Builds the ring of functions analytic at zero and a ring homomorphism to Laurent series
via Taylor expansion, showing it detects local vanishing and respects pointwise inverses
and the identity germ.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticNonvanishingInputs

@[expose] public section

namespace ArithmeticResults

namespace AnalyticGermToLaurent

open PowerSeries Filter Topology

theorem coeff_taylor_series (f : ℂ → ℂ) (n : ℕ) :
    coeff n (taylorSeries2 f) = iteratedDeriv n f 0 / n.factorial := by
  simp [taylorSeries2, coeff_mk]

theorem constant_coeff_taylor_series3 (f : ℂ → ℂ) :
    constantCoeff (taylorSeries2 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylor_series]
  simp

theorem taylor_series_congr_eventually {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) :
    taylorSeries2 f = taylorSeries2 g := by
  ext n
  rw [coeff_taylor_series, coeff_taylor_series, h.iteratedDeriv_eq n]

theorem taylor_series_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s + g s) = taylorSeries2 f + taylorSeries2 g := by
  ext n
  rw [map_add, coeff_taylor_series, coeff_taylor_series, coeff_taylor_series,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem taylor_series_sub {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s - g s) = taylorSeries2 f - taylorSeries2 g := by
  ext n
  rw [map_sub, coeff_taylor_series, coeff_taylor_series, coeff_taylor_series,
    iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem taylor_series_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries2 (fun s ↦ f s * g s) = taylorSeries2 f * taylorSeries2 g := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [coeff_taylor_series, coeff_taylor_series]
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h : ((n.choose i : ℕ) : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have h1 : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h2 : ((n - i).factorial : ℂ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have h3 : ((n.choose i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi').ne'
  rw [← h]
  field_simp

theorem taylor_series_const (c : ℂ) : taylorSeries2 (fun _ ↦ c) = C c := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_const, coeff_C]
  split_ifs with h
  · simp [h]
  · simp

theorem taylor_series_id : taylorSeries2 (fun s ↦ s) = X := by
  ext n
  rw [coeff_taylor_series, iteratedDeriv_fun_id_zero, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

theorem eventually_eq_zero_of_taylor_series_eq_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : taylorSeries2 f = 0) : f =ᶠ[𝓝 0] 0 := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  have hd : DifferentiableOn ℂ f (Metric.ball 0 r) := hfr.differentiableOn
  have hz : ∀ n, iteratedDeriv n f 0 = 0 := fun n ↦ by
    have := congrArg (coeff n) h
    rw [coeff_taylor_series, map_zero, div_eq_zero_iff] at this
    exact this.resolve_right (by exact_mod_cast n.factorial_ne_zero)
  filter_upwards [Metric.ball_mem_nhds 0 hr] with z hz'
  rw [← Complex.taylorSeries_eq_on_ball' hz' hd]
  simp [hz]

def analyticAtZeroRing : Subring (ℂ → ℂ) where
  carrier := {f | AnalyticAt ℂ f 0}
  mul_mem' ha hb := AnalyticAt.mul ha hb
  one_mem' := analyticAt_const
  add_mem' ha hb := AnalyticAt.add ha hb
  zero_mem' := analyticAt_const
  neg_mem' ha := AnalyticAt.neg ha

theorem analyticAt_of_mem2 (f : analyticAtZeroRing) : AnalyticAt ℂ (f : ℂ → ℂ) 0 := f.2

noncomputable def toLaurentSeries2 : analyticAtZeroRing →+* LaurentSeries ℂ where
  toFun f := HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 f)
  map_one' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 fun _ ↦ (1 : ℂ)) = 1
    rw [taylor_series_const, map_one, map_one]
  map_mul' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 fun s ↦ f.1 s * g.1 s) = _
    rw [taylor_series_mul f.2 g.2, map_mul]
  map_zero' := by
    change HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 fun _ ↦ (0 : ℂ)) = 0
    rw [taylor_series_const, map_zero, map_zero]
  map_add' f g := by
    change HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 fun s ↦ f.1 s + g.1 s) = _
    rw [taylor_series_add f.2 g.2, map_add]

def evalAt2 (t : ℂ) : analyticAtZeroRing →+* ℂ :=
  (Pi.evalRingHom (fun _ : ℂ ↦ ℂ) t).comp analyticAtZeroRing.subtype

theorem evalAt_apply (t : ℂ) (f : analyticAtZeroRing) : evalAt2 t f = (f : ℂ → ℂ) t := rfl

theorem toLaurent_eq_of_eventually_eq {f g : analyticAtZeroRing}
    (h : ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t f = evalAt2 t g) :
    toLaurentSeries2 f = toLaurentSeries2 g :=
  congrArg (HahnSeries.ofPowerSeries ℤ ℂ) (taylor_series_congr_eventually h)

theorem eventually_eval_zero_of_toLaurent_zero {f : analyticAtZeroRing} (h : toLaurentSeries2 f = 0) :
    ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t f = 0 := by
  have h' : taylorSeries2 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h
  exact eventually_eq_zero_of_taylor_series_eq_zero f.2 h'

theorem toLaurent_ne_zero_of_eval_zero_ne {f : analyticAtZeroRing} (h : evalAt2 0 f ≠ 0) : toLaurentSeries2 f ≠ 0 := by
  intro h0
  have h' : taylorSeries2 (f : ℂ → ℂ) = 0 :=
    (map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective).1 h0
  apply h
  rw [evalAt_apply, ← constant_coeff_taylor_series3 (f : ℂ → ℂ), h', map_zero]

noncomputable def pointwiseInv (f : analyticAtZeroRing) (h : evalAt2 0 f ≠ 0) : analyticAtZeroRing :=
  ⟨fun t ↦ ((f : ℂ → ℂ) t)⁻¹, AnalyticAt.inv f.2 h⟩

theorem evalAt_pointwiseInv (f : analyticAtZeroRing) (h : evalAt2 0 f ≠ 0) (t : ℂ) :
    evalAt2 t (pointwiseInv f h) = (evalAt2 t f)⁻¹ := rfl

theorem toLaurent_pointwiseInv (f : analyticAtZeroRing) (h : evalAt2 0 f ≠ 0) :
    toLaurentSeries2 (pointwiseInv f h) = (toLaurentSeries2 f)⁻¹ := by
  have hc : ∀ᶠ t in 𝓝 (0 : ℂ), evalAt2 t f ≠ 0 :=
    (analyticAt_of_mem2 f).continuousAt.eventually_ne h
  have h1 : toLaurentSeries2 (pointwiseInv f h * f) = toLaurentSeries2 1 := toLaurent_eq_of_eventually_eq (by
    filter_upwards [hc] with t ht
    rw [map_mul, evalAt_pointwiseInv, map_one, inv_mul_cancel₀ ht])
  rw [map_mul, map_one] at h1
  exact eq_inv_of_mul_eq_one_left h1

def identityGerm : analyticAtZeroRing := ⟨fun t ↦ t, analyticAt_id⟩

theorem toLaurent_identityGerm : toLaurentSeries2 identityGerm = HahnSeries.single 1 1 := by
  change HahnSeries.ofPowerSeries ℤ ℂ (taylorSeries2 fun t ↦ t) = _
  rw [taylor_series_id, HahnSeries.ofPowerSeries_X]

end AnalyticGermToLaurent

end ArithmeticResults
