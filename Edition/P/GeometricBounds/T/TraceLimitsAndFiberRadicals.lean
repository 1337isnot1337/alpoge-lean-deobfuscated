/- Reading edition
Deduces vanishing on a special fiber from zero limits of all trace pairings and converts
fiberwise vanishing into radical ideal membership.
-/

import P.GeometricBounds.D.DifferentialMetricsAndCuspGrowthInputs
import P.GeometricBounds.A.ApproximationByNearbyFiberPoints
import P.GeometricBounds.F.FiberEvaluationIndependence
import P.GeometricBounds.P.PolynomialBasisFiberQuotients

noncomputable section

open Set Filter Topology
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open LaurentBasics

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ a : A} {b : Fin k → A}

theorem fiber_vanishes_of_trace_tendsto_zero (hb : IsPolyBasis φ b) (hk : 0 < k)
    (hCardEventually2 : ∀ᶠ T in cofinite, (periodPoints2 φ T).ncard = k) {β : ℂ}
    (h : ∀ y, Tendsto (fun T => ∑ᶠ x ∈ periodPoints2 φ T, x y * x a) (𝓝[≠] β) (𝓝 0)) : ∀ x ∈ periodPoints2 φ β, x a = 0 := by
  intro x hx
  by_contra hxa
  have hβ := hb.periodPoints_finite β
  obtain ⟨y, hy, hy'⟩ := exists_separator_of_finite (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  set v : A := algebraMap ℂ A (x a)⁻¹ * y with hWitness
  have h₁ : x (v * a) = 1 := by simp [hWitness, hy, hxa]
  have h₀ : ∀ q ∈ periodPoints2 φ β, 0 ≤ (q (v * a)).re := fun q hq => by
    rcases eq_or_ne q x with rfl | hNonzero
    · simp [h₁]
    · simp [hWitness, hy' q ⟨hq, hNonzero⟩]
  have hε : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hClose : ∀ w q : A →ₐ[ℂ] ℂ, ‖w (v * a) - q (v * a)‖ < 1 / (2 * k) →
      (q (v * a)).re ≤ (w v * w a).re + 1 / (2 * k) := fun w q hw => by
    have := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [Complex.sub_re, map_mul w] at this
    linarith
  obtain ⟨T, hT, hcard, hTSpec, hex⟩ := ((((Complex.continuous_re.tendsto 0).comp (h v)).eventually
    (eventually_lt_nhds (show (0 : ℂ).re < 1 / 2 by simp))).and ((hCardEventually2.filter_mono (nhdsNE_le_cofinite β)).and
      (((hb.eventually_fiber_near_central_fiber β (fun _ : Unit => v * a) hε).and
        (hb.eventually_full_fiber_approximates hk hβ hx (fun _ : Unit => v * a) hε)).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨w₀, hw₀, hw0Spec⟩ := hex hcard
  have hfin := hb.periodPoints_finite T
  rw [Function.comp_apply, finsum_mem_eq_finite_toFinset_sum _ hfin, Complex.re_sum] at hT
  have hsum := Finset.single_le_sum (f := fun w : A →ₐ[ℂ] ℂ => (w v * w a).re + 1 / (2 * k)) (fun w hw => by
    obtain ⟨q, hq, hq'⟩ := hTSpec w (hfin.mem_toFinset.1 hw)
    exact (h₀ q hq).trans (hClose w q (hq' ()))) (hfin.mem_toFinset.2 hw₀)
  have hSum := hClose w₀ x (hw0Spec ())
  rw [Finset.sum_add_distrib, Finset.sum_const, ← ncard_eq_toFinset_card _ hfin, hcard, nsmul_eq_mul,
    show (k : ℝ) * (1 / (2 * k)) = 1 / 2 by field_simp] at hsum
  rw [h₁, Complex.one_re] at hSum
  linarith

theorem mem_fiber_radical_of_vanishing (hb : IsPolyBasis φ b) {β : ℂ} (h : ∀ x ∈ periodPoints2 φ β, x a = 0) :
    a ∈ (Ideal.span {φ - algebraMap ℂ A β}).radical := by
  rw [Ideal.radical_eq_sInf]
  refine Ideal.mem_sInf.2 fun {P} hP => ?_
  obtain ⟨x, hx, rfl⟩ := hb.exists_periodPoint_ker_eq β P hP.2 (hP.1 (Ideal.mem_span_singleton_self _))
  exact h x hx

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
