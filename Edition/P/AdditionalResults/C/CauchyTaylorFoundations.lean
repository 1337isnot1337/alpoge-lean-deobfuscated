/- Reading edition
P.M54433 · The Taylor remainder of a dominated function

Let ρ > 0. Suppose f is holomorphic in the open disc of radius ρ about ζ and continuous
on the closed disc. If |f| ≤ M there, its Taylor coefficients at ζ satisfy |aₗ|ρˡ ≤ M
(source lines 11–26). With x = |t − ζ|/ρ ≤ 1/2, the terms from degree n on add up to at most
Mxⁿ(1 + x + x² + …) ≤ 2Mxⁿ (lines 28–72). The factor 2 comes from x ≤ 1/2.

Now let f be Taylor-dominated with data (μ, κ, ρ), so that M = κ|aₗ|ρˡ for some l ≤ μ. Take
n = μ + 1. Since x ≤ 1/2 and l ≤ μ, we have x^(μ + 1) ≤ x^(l + 1), and ρˡxˡ = |t − ζ|ˡ. The
remainder after degree μ is therefore at most 2κx · |aₗ||t − ζ|ˡ (lines 74–102). For t close
to ζ this is a small multiple of one of the terms that are kept. The multiple 2κ|t − ζ|/ρ is
the same for all f with these data, and P.M78620 and P.M11891 rely on this.

Lines 104–125 prove a separate fact. The zeros in the upper half-plane of a holomorphic
function that is not identically zero there are countable. The half-plane is convex, hence
connected, so the identity theorem makes each zero isolated.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.AnalyticFoundations

open Complex Metric Filter Topology

theorem cauchy_coeff_bound (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖ModularUnlikelyIntersections.taylorCoeff l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have hRhoPowPos2 : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ hRhoPowPos2] at h
  have e1 : ‖ModularUnlikelyIntersections.taylorCoeff l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [ModularUnlikelyIntersections.taylorCoeff, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem taylor_remainder_bound (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, ModularUnlikelyIntersections.taylorCoeff j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have hMemBall : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hMemBall
  have hs' : HasSum (fun j : ℕ => ModularUnlikelyIntersections.taylorCoeff j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => ModularUnlikelyIntersections.taylorCoeff j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [ModularUnlikelyIntersections.taylorCoeff, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have hMNonneg : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize hNormEq28 : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := hNormEq28 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖ModularUnlikelyIntersections.taylorCoeff (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := cauchy_coeff_bound f ζ ρ M hρ hf hM (j + n)
    have hRhoPowPos : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ hRhoPowPos.ne']
    rw [norm_mul, norm_pow, hNormEq28, e2]
    calc ‖ModularUnlikelyIntersections.taylorCoeff (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖ModularUnlikelyIntersections.taylorCoeff (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hMNonneg (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem dominated_taylor_remainder (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (hAnalytic26 : ModularUnlikelyIntersections.A.IsTaylorDominated μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), ModularUnlikelyIntersections.taylorCoeff j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖ModularUnlikelyIntersections.taylorCoeff l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, hLevelSpec, -, hbound⟩ := hAnalytic26
  refine ⟨l, hLevelSpec, ?_⟩
  have hDiffCont : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := taylor_remainder_bound f ζ ρ (κ * ‖ModularUnlikelyIntersections.taylorCoeff l f ζ‖ * ρ ^ l) hρ hDiffCont hbound (μ + 1) t ht
  refine h.trans ?_
  generalize hNormEq28 : ‖t - ζ‖ = s at ht ⊢
  have hNormNonneg := norm_nonneg (ModularUnlikelyIntersections.taylorCoeff l f ζ)
  generalize ‖ModularUnlikelyIntersections.taylorCoeff l f ζ‖ = A at hNormNonneg ⊢
  have hs0 : 0 ≤ s := hNormEq28 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hKappaNonneg : 0 ≤ κ := by linarith
  have hRatioPowLe : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hKappaNonneg hNormNonneg) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left hRatioPowLe hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem is_open_upper_half_plane : IsOpen ModularUnlikelyIntersections.upperHalf := isOpen_lt continuous_const Complex.continuous_im

theorem isPreconnected_upper : IsPreconnected ModularUnlikelyIntersections.upperHalf := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem zeros_countable_upper (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f ModularUnlikelyIntersections.upperHalf) (p : ℂ)
    (hp : p ∈ ModularUnlikelyIntersections.upperHalf) (hfp : f p ≠ 0) : {u | u ∈ ModularUnlikelyIntersections.upperHalf ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f ModularUnlikelyIntersections.upperHalf := hf.analyticOnNhd is_open_upper_half_plane
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_upper hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz hPointSupport
  by_contra hNonzero
  exact hz hNonzero hPointSupport.2

end ModularUnlikelyIntersections.A.AnalyticFoundations

namespace ModularUnlikelyIntersections.A

theorem cauchy_coeff_estimate : ModularUnlikelyIntersections.A.CauchyCoeffEstimate := fun f ζ ρ M hρ hf hM l =>
  AnalyticFoundations.cauchy_coeff_bound f ζ ρ M hρ hf hM l

theorem taylor_remainder_estimate : ModularUnlikelyIntersections.A.TaylorRemainderEstimate := fun f ζ ρ M hρ hf hM n t ht =>
  AnalyticFoundations.taylor_remainder_bound f ζ ρ M hρ hf hM n t ht

theorem dominated_remainder_estimate : ModularUnlikelyIntersections.A.DominatedTaylorRemainder := fun μ κ ρ f ζ hρ hAnalytic26 t ht =>
  AnalyticFoundations.dominated_taylor_remainder μ κ ρ f ζ hρ hAnalytic26 t ht

theorem zeros_countable_estimate : ModularUnlikelyIntersections.A.ZerosCountableUpper := fun f hf ⟨p, hp, hfp⟩ =>
  AnalyticFoundations.zeros_countable_upper f hf p hp hfp

end ModularUnlikelyIntersections.A
