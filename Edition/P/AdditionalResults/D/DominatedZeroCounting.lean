/- Reading edition
P.M26999 · At most μ zeros near the centre

Let f be Taylor-dominated at ζ with data (μ, κ, ρ), so |f| ≤ M = κ|aₗ|ρˡ for |t − ζ| ≤ ρ, with
l ≤ μ and aₗ ≠ 0. Put θ = 1/(16κ · 8^(μ + 1)) (`doubleLowerThreshold`). Then f has at most μ
distinct zeros with |t − ζ| < θρ (source lines 51–139).

Suppose there are μ + 1 of them. Dividing them out one at a time gives f = g · ∏(t − zᵢ) with g
holomorphic for |t − ζ| < 2ρ (lines 12–35). On the circle |t − ζ| = ρ each factor is at least
ρ/2, so |g| ≤ M/(ρ/2)^(μ + 1), and the maximum principle extends this to the disc
(lines 75–97). For |t − ζ| ≤ θρ each factor is at most 2θρ. Hence |f| ≤ (4θ)^(μ + 1) M on this
small disc (lines 98–111).

Cauchy's estimate on the small disc gives |aₗ|(θρ)ˡ ≤ (4θ)^(μ + 1) κ|aₗ|ρˡ, that is
θˡ ≤ κ(4θ)^(μ + 1) (lines 113–126). Since l ≤ μ, the right side has at least one more factor θ
than the left. It is at most κ · 8^(μ + 1) · θ · θˡ = θˡ/16 by the choice of θ, a contradiction
(lines 127–139).

P.M04292 applies this to the dominated components of a family and collects their zeros in one
finite set.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace ModularUnlikelyIntersections.A.ZeroCounting

theorem exists_factor_out_zeros (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ U ∧ f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ t, f t = (∏ z ∈ F, (t - z)) * g t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun t => by simp⟩
  | insert a F ha ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
    have haF := hF a (Finset.mem_insert_self a F)
    have hga : g a = 0 := by
      have h1 := hfg a
      rw [haF.2] at h1
      have hp : (∏ z ∈ F, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        rw [sub_eq_zero] at h
        subst h
        exact ha hz
      exact (mul_eq_zero.mp h1.symm).resolve_left hp
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hU.mem_nhds haF.1)).mpr hg, fun t => ?_⟩
    have h2 := sub_smul_dslope g a t
    rw [hga, sub_zero, smul_eq_mul] at h2
    rw [hfg t, Finset.prod_insert ha, ← h2]
    ring

theorem doubleLowerThreshold_mul (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : doubleLowerThreshold μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold doubleLowerThreshold
  exact one_div_mul_cancel (by positivity)

theorem sixteen_le_threshold_denom (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have hOneLeEightPow : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end ModularUnlikelyIntersections.A.ZeroCounting

namespace ModularUnlikelyIntersections.A

open ModularUnlikelyIntersections.A.ZeroCounting

theorem zero_count_of_cauchy (h0 : CauchyCoeffEstimate) : ZeroCountBound := by
  intro μ κ ρ f ζ hρ hFunctionData
  obtain ⟨hκ, hdiff, l, hl, hDerivativeBound, hFunctionBound⟩ := hFunctionData
  set θ := doubleLowerThreshold μ κ with hThetaDef
  have hθ : 0 < θ := doubleLowerThreshold_pos μ κ hκ
  have hThetaMulEqOne : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := doubleLowerThreshold_mul μ κ hκ
  have hX := sixteen_le_threshold_denom μ κ hκ
  have hThetaLeSixteenth : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, hTSubset, hTcard⟩ := Set.exists_subset_encard_eq h1
  have hTEncard : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe hTEncard).exists_finset_coe
  have hFCard : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at hTEncard
    exact_mod_cast hTEncard
  have hFNearZeros : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := hTSubset (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := exists_factor_out_zeros f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(hFNearZeros z hz).1], (hFNearZeros z hz).2⟩)
  set M := κ * ‖taylorCoeff l f ζ‖ * ρ ^ l with hM
  have hHalfRhoPowPos : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have hGNormBoundSphere : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have hProdNorm2 : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← hFCard, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (hFNearZeros z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := hFunctionBound t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ hHalfRhoPowPos]
    nlinarith [norm_nonneg (g t)]
  have hGNormBoundBall : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact hGNormBoundSphere
    · rw [closure_ball _ hρ.ne']
      exact ht
  have hFNormBoundSmallBall : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have hProdNorm2 : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← hFCard, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (hFNearZeros z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul hProdNorm2 (hGNormBoundBall t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have hThetaRhoPos : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ hThetaRhoPos
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) hFNormBoundSmallBall l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖taylorCoeff l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖taylorCoeff l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr hDerivativeBound) (by positivity)
  have hThetaPowLe : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖taylorCoeff l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖taylorCoeff l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have hThetaPowLe2 : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have hFourPowLeEightPow : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hThetaPowPos : 0 < θ ^ l := pow_pos hθ l
  have hThetaPowLeMul : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at hThetaPowLe
    have hKappaNonneg : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := hThetaPowLe
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have hKappaThetaEq : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination hThetaMulEqOne / 16
  rw [hKappaThetaEq] at hThetaPowLeMul
  linarith

theorem zero_count_bound : ZeroCountBound := zero_count_of_cauchy cauchy_coeff_estimate

end ModularUnlikelyIntersections.A
