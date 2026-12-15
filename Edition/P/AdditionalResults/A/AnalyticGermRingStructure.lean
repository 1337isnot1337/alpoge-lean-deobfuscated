/- Reading edition
P.M56658 · Why do analytic germs at 0 behave like power series in one variable?

The theorem `germ_ring_structure` (source lines 86–88) collects four facts about the ring of germs
at 0 of analytic functions (`analyticGerms`).

· Substitutions compose (13–20). Applying t ↦ t^(e′) and then t ↦ tᵉ gives t ↦ t^(e e′), because
  (tᵉ)^(e′) = t^(e e′).
· Order of vanishing (36–48). A nonzero germ g has a finite order n at 0, so g(t) = tⁿ h(t) near 0
  with h analytic and h(0) ≠ 0. Then 1/h is analytic at 0, so the germ of h is a unit (28–34).
· Logarithms of units (50–64). A unit h has h(0) ≠ 0. The quotient h(t)/h(0) is 1 at t = 0 and
  stays in the slit plane near 0, where the principal logarithm is analytic. Hence
    log h(0) + log(h(t)/h(0))
  is an analytic germ whose exponential is h. Dividing by h(0) first is what makes this work when
  h(0) is a negative real number.
· No zero divisors (68–80). An analytic function is either zero near 0 or has no zero in a small
  punctured disc. Two germs of the second kind have a nonzero product.

P.M80464 reads off the exponent k of tᵏ times a unit for each coefficient of a polynomial, and
compares these exponents.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Filter Topology

namespace ModularUnlikelyIntersections.P.AnalyticGermRing

open ModularUnlikelyIntersections.P

theorem powSubst_comp (e e' : ℕ+) (f : analyticGerms) : powSubst e (powSubst e' f) = powSubst (e * e') f := by
  obtain ⟨_, g, hg, rfl⟩ := f
  apply Subtype.ext
  show (((g ∘ fun t : ℂ => t ^ (e' : ℕ)) ∘ fun t : ℂ => t ^ (e : ℕ) : ℂ → ℂ) : ComplexGerm) =
    ((g ∘ fun t : ℂ => t ^ ((e * e' : ℕ+) : ℕ) : ℂ → ℂ) : ComplexGerm)
  congr 1
  funext t
  simp only [Function.comp, PNat.mul_coe, ← pow_mul]

theorem eventually_ne_zero_of_analytic3 {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : ℂ), h z ≠ 0 :=
  hh.continuousAt.eventually_ne h0

noncomputable def mk (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) : analyticGerms := ⟨(h : ComplexGerm), h, hh, rfl⟩

theorem isUnit_mk_of_ne_zero {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (h0 : h 0 ≠ 0) : IsUnit (mk h hh) := by
  refine isUnit_iff_exists_inv.mpr ⟨mk h⁻¹ (hh.inv h0), ?_⟩
  apply Subtype.ext
  show ((h * h⁻¹ : ℂ → ℂ) : ComplexGerm) = ((fun _ => (1 : ℂ) : ℂ → ℂ) : ComplexGerm)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_ne_zero_of_analytic3 hh h0] with z hz
  simp [hz]

theorem exists_eq_uniformizer_pow_mul_unit (f : analyticGerms) (hf : f ≠ 0) : ∃ (k : ℕ) (u : analyticGerms), IsUnit u ∧ f = germVar ^ k * u := by
  obtain ⟨_, g, hg, rfl⟩ := f
  cases hOrder12 : analyticOrderAt g 0 with
  | top =>
    exact absurd (Subtype.ext (Germ.coe_eq.mpr (analyticOrderAt_eq_top.mp hOrder12))) hf
  | coe n =>
    obtain ⟨h, hh, h0, hfac⟩ := hg.analyticOrderAt_eq_natCast.mp hOrder12
    refine ⟨n, mk h hh, isUnit_mk_of_ne_zero hh h0, ?_⟩
    apply Subtype.ext
    show ((g : ℂ → ℂ) : ComplexGerm) = ((fun t : ℂ => t : ℂ → ℂ) : ComplexGerm) ^ n * (h : ComplexGerm)
    rw [← Germ.coe_pow, ← Germ.coe_mul, Germ.coe_eq]
    filter_upwards [hfac] with z hz
    simp [hz]

theorem exists_log_of_isUnit (u : analyticGerms) (hu : IsUnit u) : ∃ g : analyticGerms, (u : ComplexGerm) = Germ.map Complex.exp (g : ComplexGerm) := by
  obtain ⟨_, h, hh, rfl⟩ := u
  have h0 : h 0 ≠ 0 := (hu.map ev).ne_zero
  set c := Complex.log (h 0)
  have ha : AnalyticAt ℂ (fun t => c + Complex.log (h t / h 0)) 0 := by
    refine analyticAt_const.add ?_
    refine (analyticAt_clog ?_).comp (hh.div_const)
    simp [h0, Complex.one_mem_slitPlane]
  refine ⟨mk _ ha, ?_⟩
  show ((h : ℂ → ℂ) : ComplexGerm) = ((Complex.exp ∘ fun t => c + Complex.log (h t / h 0) : ℂ → ℂ) : ComplexGerm)
  refine Germ.coe_eq.mpr ?_
  filter_upwards [eventually_ne_zero_of_analytic3 hh h0] with z hz
  simp only [Function.comp, Complex.exp_add, c, Complex.exp_log h0,
    Complex.exp_log (div_ne_zero hz h0)]
  field_simp

instance instNontrivialGerm : Nontrivial analyticGerms := ⟨⟨germVar, 0, germVar_ne_zero⟩⟩

instance instNoZeroDivisorsGerm : NoZeroDivisors analyticGerms := by
  refine ⟨fun {a b} hab => ?_⟩
  obtain ⟨_, g, hg, rfl⟩ := a
  obtain ⟨_, k, hk, rfl⟩ := b
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h1 | h1
  · exact Or.inl (Subtype.ext (Germ.coe_eq.mpr h1))
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h2 | h2
  · exact Or.inr (Subtype.ext (Germ.coe_eq.mpr h2))
  exfalso
  have h3 : ((g * k : ℂ → ℂ) : ComplexGerm) = ((fun _ => (0 : ℂ) : ℂ → ℂ) : ComplexGerm) := congrArg Subtype.val hab
  have h4 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z * k z = 0 := nhdsWithin_le_nhds (Germ.coe_eq.mp h3)
  obtain ⟨z, hzFirst, hz2, hz3⟩ := (h1.and (h2.and h4)).exists
  exact mul_ne_zero hzFirst hz2 hz3

end ModularUnlikelyIntersections.P.AnalyticGermRing

namespace ModularUnlikelyIntersections.P

theorem germ_ring_structure : GermRingStructure :=
  ⟨AnalyticGermRing.powSubst_comp, AnalyticGermRing.exists_eq_uniformizer_pow_mul_unit, AnalyticGermRing.exists_log_of_isUnit,
    NoZeroDivisors.to_isDomain analyticGerms⟩

end ModularUnlikelyIntersections.P
