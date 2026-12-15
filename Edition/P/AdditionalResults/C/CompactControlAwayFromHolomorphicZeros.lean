/- Reading edition
P.M73602 · Which points control the size of every holomorphic function near x?

Let V be an open set in a finite-dimensional complex normed space, let x ∈ V, and let b be
holomorphic on V and not identically zero near x. Then there are a neighbourhood N of x and a
compact set K ⊆ V with b ≠ 0 on K such that, for every g holomorphic on V and every z ∈ N,
  |g(z)| ≤ |g(w)|  for some w ∈ K
(`exists_compact_max_modulus`, source lines 12–56). The sets K and N do not depend on g.

· A good direction (16–31). Choose y close to x with b(y) ≠ 0 and put L(z, ζ) = z + ζ(y − x). The
  function ζ ↦ b(L(x, ζ)) is holomorphic near the closed unit disc and is not 0 at ζ = 1. By the
  identity theorem it is not identically zero near ζ = 0, so 0 is at most an isolated zero.
· A good circle (32–45). Hence b(L(x, ζ)) ≠ 0 on some circle |ζ| = r with 0 < r ≤ 1. The disc
  |ζ| ≤ r and this circle are compact. So for z in a small closed ball around x the points L(z, ζ)
  with |ζ| ≤ r stay in V, and b(L(z, ζ)) ≠ 0 for |ζ| = r.
· The set K consists of the points L(z, ζ) with z in this ball and |ζ| = r, and N is the ball
  (46–49).
· The maximum principle for ζ ↦ g(L(z, ζ)) on the disc |ζ| ≤ r bounds |g(z)|, the absolute value at
  the centre, by the absolute value at a point of the circle (50–56).

Example: V = ℂ, x = 0 and b(z) = z. Here K is a closed annulus around 0 that avoids 0.

Lines 8–10 turn holomorphic functions into analytic ones through P.M11525. P.M63862 uses this
conversion, and P.M76826 uses the sets K and N to bound functions that are known only where b ≠ 0.
-/

import P.AdditionalResults.A.AnalyticityFromComplexLineDerivatives

namespace ThetaArithmetic.T.CompactHolomorphicControl

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

theorem analyticOnNhd_of_differentiableOn {V : Set E} (hV : IsOpen V) {g : E → ℂ} (h : DifferentiableOn ℂ g V) :
    AnalyticOnNhd ℂ g V := Transcendence.K.analyticOnNhd_of_line_deriv hV h.continuousOn fun u hu _ =>
  DifferentiableAt.comp (g := g) _ (by simpa using h.differentiableAt (hV.mem_nhds hu)) (by fun_prop)

theorem exists_compact_max_modulus {V : Set E} (hV : IsOpen V) {x : E} (hx : x ∈ V) {b : E → ℂ}
    (hb : DifferentiableOn ℂ b V) (h0 : ∃ᶠ z in 𝓝 x, b z ≠ 0) : ∃ K N : Set E, IsCompact K ∧ N ∈ 𝓝 x ∧
      (∀ w ∈ K, w ∈ V ∧ b w ≠ 0) ∧ ∀ g : E → ℂ, DifferentiableOn ℂ g V → ∀ z ∈ N, ∃ w ∈ K, ‖g z‖ ≤ ‖g w‖ := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨y, hyPos, one_le_y⟩ := (h0.and_eventually (ball_mem_nhds x ε0)).exists
  let L : E → ℂ → E := fun z ζ => z + ζ • (y - x)
  have c1_2 : Continuous fun q : E × ℂ => L q.1 q.2 := by fun_prop
  have m : ∀ ζ ∈ closedBall (0 : ℂ) 1, L x ζ ∈ ball x ε := fun ζ hζ => by
    rw [dist_eq_norm] at one_le_y
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hζ)).trans_lt one_le_y
  have hAnalytic2 : AnalyticOnNhd ℂ (fun ζ => b (L x ζ)) (L x ⁻¹' ball x ε) :=
    (hb.comp (f := L x) (s := L x ⁻¹' ball x ε) (by fun_prop) fun ζ hζ => hε hζ).analyticOnNhd
      (isOpen_ball.preimage (by fun_prop))
  have ne := (hAnalytic2 0 (m 0 (by simp))).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun e =>
    hyPos (by
      simpa [L] using (hAnalytic2.mono m).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_closedBall _ _).isPreconnected (mem_closedBall_self zero_le_one) e
        (show (1 : ℂ) ∈ closedBall 0 1 by simp))
  obtain ⟨ρ, hRhoPositive, hρ⟩ := Metric.mem_nhdsWithin_iff.1 ne
  obtain ⟨r, hrZeroCond, r1, r2⟩ : ∃ r : ℝ, 0 < r ∧ r < ρ ∧ r ≤ 1 :=
    ⟨min (ρ / 2) 1, by positivity, (min_le_left _ _).trans_lt (half_lt_self hRhoPositive), min_le_right _ _⟩
  have o : IsOpen {w | w ∈ V ∧ b w ≠ 0} :=
    hb.continuousOn.isOpen_inter_preimage hV isOpen_compl_singleton
  have e1 := (isCompact_closedBall (0 : ℂ) r).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun z ζ => L z ζ ∈ V) fun ζ hζ => c1_2.continuousAt.eventually
      (hV.mem_nhds (hε (m ζ (closedBall_subset_closedBall r2 hζ))))
  have e2 := (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually (x₀ := x)
    (P := fun z ζ => L z ζ ∈ V ∧ b (L z ζ) ≠ 0) fun ζ hζ => (c1_2.tendsto (x, ζ)).eventually
      (p := fun w => w ∈ V ∧ b w ≠ 0) (o.mem_nhds ⟨hε (m ζ (closedBall_subset_closedBall r2
        (sphere_subset_closedBall hζ))),
        (hρ ⟨sphere_subset_ball r1 hζ, ne_of_mem_sphere hζ hrZeroCond.ne'⟩ :)⟩)
  obtain ⟨η, hEtaPos, hη⟩ := nhds_basis_closedBall.mem_iff.1 (e1.and e2)
  refine ⟨_, _, ((isCompact_closedBall x η).prod (isCompact_sphere (0 : ℂ) r)).image c1_2,
    closedBall_mem_nhds x hEtaPos, ?_, fun g hg z hz => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hη hq.1).2 _ hq.2
  obtain ⟨ζ, hZetaX, hMax3⟩ := Complex.exists_mem_frontier_isMaxOn_norm (f := fun ζ => g (L z ζ))
    (isBounded_ball (x := 0) (r := r)) ⟨0, mem_ball_self hrZeroCond⟩ (DifferentiableOn.diffContOnCl (by
      rw [closure_ball _ hrZeroCond.ne']
      exact hg.comp (by fun_prop) (hη hz).1))
  rw [frontier_ball _ hrZeroCond.ne'] at hZetaX
  exact ⟨_, ⟨(z, ζ), ⟨hz, hZetaX⟩, rfl⟩, by simpa [L] using hMax3 (subset_closure (mem_ball_self hrZeroCond))⟩

variable {A D : Set E} {Λ : Set E} {τ y : E → Fin 2 → ℂ}
end ThetaArithmetic.T.CompactHolomorphicControl
