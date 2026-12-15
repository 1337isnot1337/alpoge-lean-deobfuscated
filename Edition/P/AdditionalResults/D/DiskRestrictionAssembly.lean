/- Reading edition
P.M25400 · From small discs to the disc |q| ≤ 1/4, uniformly in the coefficients

Fix holomorphic functions g₁, …, g_N on the unit disc. The components of the vectors c_a are
linear combinations of the gⱼ, and no c_a vanishes identically on the disc. For 0 < r, η ≤ 1/4 the
theorem covers |q| ≤ 1/4 by at most C · r⁻² · log(1/η) pieces in the sense of P.M98662. The
constant C depends on the gⱼ and on the bounds m and p for the sizes, and not on the
coefficients of the combinations (source lines 60–131).

This uniformity comes from P.M28201 (`UniformTaylorDominance`), applied with ρ = 1/8 to the
closed disc |ζ| ≤ 1/2 (lines 62–65). It gives one pair (μ, κ) for all combinations that are not
identically zero. Lines 13–18 allow κ to be replaced by max(κ, 1).

The closed disc |q| ≤ 1/4 is compact, so finitely many discs of radius θ/16 with centres in it
cover it (lines 71–73). Around a centre z the local bound of P.M98662 is used with the same
ρ. The disc of radius 3ρ = 3/8 about z lies in the unit disc, and the disc of radius θ/8 lies
in |ζ| ≤ 1/2. A combination is either zero on the whole unit disc or dominated at every point
needed (lines 87–104). In the second case a nonzero Taylor coefficient at z rules out vanishing
identically on a neighbourhood of z. This gives the component P.M98662 needs (lines 105–119).

Adding the local bounds multiplies the constant by the number of discs (lines 120–131). The
uniform dominance, the local bound and two facts about covers are arguments of the theorem.
P.M39521 inserts their proofs.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.StripRestriction

open Metric

noncomputable section

theorem taylorDominated_mono_kappa {μ : ℕ} {κ κ' ρ : ℝ} {f : ℂ → ℂ} {ζ : ℂ} (hρ : 0 ≤ ρ) (h : κ ≤ κ')
    (htd : IsTaylorDominated μ κ ρ f ζ) : IsTaylorDominated μ κ' ρ f ζ := by
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1.trans h, hd, l, hl, ha, fun t ht => (hb t ht).trans ?_⟩
  have h0 : 0 ≤ ‖taylorCoeff l f ζ‖ * ρ ^ l := by positivity
  nlinarith

theorem taylorDominated_congr {μ : ℕ} {κ ρ : ℝ} {f f' : ℂ → ℂ} {ζ : ℂ} {O : Set ℂ} (hO : IsOpen O)
    (hρ : 0 < ρ) (hsub : ball ζ (2 * ρ) ⊆ O) (heq : Set.EqOn f f' O) (htd : IsTaylorDominated μ κ ρ f ζ) :
    IsTaylorDominated μ κ ρ f' ζ := by
  have hζ : ζ ∈ O := hsub (mem_ball_self (by linarith))
  have hEventuallyEq7 : f =ᶠ[nhds ζ] f' := Filter.eventuallyEq_of_mem (hO.mem_nhds hζ) heq
  have hAdjointEq : ∀ l : ℕ, taylorCoeff l f ζ = taylorCoeff l f' ζ := fun l => by
    unfold ModularUnlikelyIntersections.taylorCoeff
    rw [hEventuallyEq7.iteratedDeriv_eq l]
  obtain ⟨h1, hd, l, hl, ha, hb⟩ := htd
  refine ⟨h1, hd.congr (fun x hx => (heq (hsub hx)).symm), l, hl, by rwa [← hAdjointEq l], ?_⟩
  intro t ht
  have ht' : t ∈ ball ζ (2 * ρ) := by
    rw [mem_closedBall] at ht
    rw [mem_ball]
    linarith
  rw [← heq (hsub ht'), ← hAdjointEq l]
  exact hb t ht

theorem taylorCoeff_eq_zero_of_locally_zero {f : ℂ → ℂ} {ζ : ℂ} {s : ℝ} (hs : 0 < s)
    (h : ∀ z ∈ ball ζ s, f z = 0) (l : ℕ) : taylorCoeff l f ζ = 0 := by
  have hEventuallyEq7 : f =ᶠ[nhds ζ] (fun _ => (0 : ℂ)) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hs)) (fun z hz => h z hz)
  unfold ModularUnlikelyIntersections.taylorCoeff
  rw [hEventuallyEq7.iteratedDeriv_eq l]
  simp

theorem doubleLowerThreshold_le_one (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : doubleLowerThreshold μ κ ≤ 1 := by
  unfold doubleLowerThreshold
  have hOneLeEightPow : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  rw [div_le_one (by positivity)]
  nlinarith

end

end ModularUnlikelyIntersections.A.StripRestriction

namespace ModularUnlikelyIntersections.A

open Metric ModularUnlikelyIntersections.A.StripRestriction

theorem disk_restriction_of_local (h1 : UniformTaylorDominance) (hLocal : LocalRestrictionCount) (hmono : ModularUnlikelyIntersections.RestrictsWithDiagonalMono) (hModularCover : ModularUnlikelyIntersections.RestrictsWithDiagonalIUnion) : DiskRestrictionCount := by
  intro N g m p hg
  obtain ⟨μ, κ, hMuKappaSpec⟩ := h1 N g (ball 0 1) (closedBall 0 (1 / 2)) (1 / 8) isOpen_ball
    ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩) hg
    (isCompact_closedBall _ _) (by norm_num) (by norm_num)
    (fun ζ hζ => ball_subset_ball' (by rw [mem_closedBall] at hζ; linarith))
  set kappaMax := max κ 1 with hKappaLe
  have hOneLeKappaMax : 1 ≤ kappaMax := le_max_right _ _
  obtain ⟨localConst, hExpLower⟩ := hLocal μ kappaMax m p
  have hθ : 0 < doubleLowerThreshold μ kappaMax := doubleLowerThreshold_pos μ kappaMax hOneLeKappaMax
  have hThresholdLeOne : doubleLowerThreshold μ kappaMax ≤ 1 := doubleLowerThreshold_le_one μ kappaMax hOneLeKappaMax
  have hε : 0 < doubleLowerThreshold μ kappaMax * (1 / 8) / 2 := by positivity
  obtain ⟨t, htSubset, htf, hcov⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (1 / 4)) hε
  refine ⟨(htf.toFinset.card : ℝ) * localConst, ?_⟩
  intro ι _ J _ c w r η hι hBound hc hWeightWitness hr0 hr1 hEta hEtaLe
  let e := htf.toFinset.equivFin
  let centers : Fin htf.toFinset.card → ℂ := fun j => ((e.symm j : htf.toFinset) : ℂ)
  have hCenterMem : ∀ j, centers j ∈ closedBall (0 : ℂ) (1 / 4) := fun j =>
    htSubset (htf.mem_toFinset.1 (e.symm j).2)
  have hloc : ∀ j, RestrictsWithDiagonal c r η (ball (centers j) (doubleLowerThreshold μ kappaMax * (1 / 8) / 2))
      (localConst * r⁻¹ ^ 2 * Real.log (1 / η)) := by
    intro j
    have hCenterDist := hCenterMem j
    rw [mem_closedBall] at hCenterDist
    have hBallSubset : ball (centers j) (3 * (1 / 8)) ⊆ ball 0 1 := ball_subset_ball' (by linarith)
    apply hExpLower ι J c (centers j) (1 / 8) r η hι hBound (by norm_num) ?_ ?_ hr0 hr1 hEta hEtaLe
    · intro a α
      by_cases hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0
      · right
        intro ζ hζ
        have hMemClosedBall : ζ ∈ closedBall (0 : ℂ) (1 / 2) := by
          rw [mem_ball] at hζ
          rw [mem_closedBall]
          have := dist_triangle ζ (centers j) 0
          nlinarith
        have htd := taylorDominated_mono_kappa (by norm_num) (le_max_left κ 1) (hMuKappaSpec (w a α) hz ζ hMemClosedBall)
        refine taylorDominated_congr isOpen_ball (by norm_num) ?_ (fun q hq => (hc a α q hq).symm) htd
        rw [mem_closedBall] at hMemClosedBall
        exact ball_subset_ball' (by linarith)
      · left
        push Not at hz
        intro z hz'
        rw [hc a α z (hBallSubset hz')]
        exact hz z (hBallSubset hz')
    · intro a
      obtain ⟨α, q, hq, hAlphaSpec⟩ := hWeightWitness a
      refine ⟨α, ?_⟩
      have hz : ∃ u ∈ ball (0 : ℂ) 1, ∑ i, w a α i * g i u ≠ 0 :=
        ⟨q, hq, by rwa [← hc a α q hq]⟩
      have hMemClosedBall : centers j ∈ closedBall (0 : ℂ) (1 / 2) := by
        rw [mem_closedBall]
        linarith
      obtain ⟨-, -, l, -, hlSpec, -⟩ := hMuKappaSpec (w a α) hz (centers j) hMemClosedBall
      by_contra hEvalZero34
      push Not at hEvalZero34
      apply hlSpec
      refine taylorCoeff_eq_zero_of_locally_zero (s := 3 * (1 / 8)) (by norm_num) (fun z hz' => ?_) l
      rw [← hc a α z (hBallSubset hz')]
      exact hEvalZero34 z hz'
  have hU := hModularCover ι J c r η htf.toFinset.card (fun j => ball (centers j) (doubleLowerThreshold μ kappaMax * (1 / 8) / 2))
    (fun _ => localConst * r⁻¹ ^ 2 * Real.log (1 / η)) hloc
  refine hmono ι J c r r η η _ _ _ _ le_rfl le_rfl ?_ ?_ hU
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 (hcov hz)
    refine Set.mem_iUnion.2 ⟨e ⟨x, htf.mem_toFinset.2 hx⟩, ?_⟩
    show z ∈ ball ((e.symm (e ⟨x, htf.mem_toFinset.2 hx⟩) : htf.toFinset) : ℂ) _
    rw [Equiv.symm_apply_apply]
    exact hzx
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq
    ring

end ModularUnlikelyIntersections.A
