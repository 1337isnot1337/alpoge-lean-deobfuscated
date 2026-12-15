/- Reading edition
Proves closed balls are closed convex sets, derives an explicit squared-distance bound for
uniform barycenters under square-root Lipschitz separation, and specializes it to
differences of place functionals on zero-volume elements.
-/

module

public import P.Zeta.B.BarycenterConcavityAndDistanceDrop
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZetaTheory.Local2.BarycenterBounds
open AuxiliaryTheory AuxiliaryTheory.CompleteCATZeroSpace

variable {X : Type*} [MetricSpace X] [CompleteCATZeroSpace X] [Nonempty X] {ι : Type*}

omit [Nonempty X] in
theorem closed_convex_set_closed_ball (x : X) {r : ℝ} (hr : 0 ≤ r) : ClosedConvexSet (Metric.closedBall x r) where
  closed := Metric.isClosed_closedBall
  convex := by
    intro p hp q hq t ht
    have h := dist_sq_interp_le p q x ht
    rw [Metric.mem_closedBall, dist_comm] at hp hq ⊢
    have hp2 : dist x p ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hp 2
    have hDistXQSqLeRSq : dist x q ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ dist_nonneg hq 2
    have htNonneg : 0 ≤ t := ht.1
    have hOneSubTNonneg : 0 ≤ 1 - t := by linarith [ht.2]
    have hpq : 0 ≤ t * (1 - t) * dist p q ^ 2 := by positivity
    have h2 : dist x (interp p q t) ^ 2 ≤ r ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hp2 hOneSubTNonneg, mul_le_mul_of_nonneg_left hDistXQSqLeRSq htNonneg]
    exact (pow_le_pow_iff_left₀ dist_nonneg hr (by norm_num)).1 h2
  ne := ⟨x, Metric.mem_closedBall_self hr⟩

theorem dist_sq_firstMoment_le_of_lip_sqrt {K : Set X} (hK : ClosedConvexSet K) {s : Finset ι} (hs : s.Nonempty) {x : ι → X}
    (hx : ∀ k ∈ s, x k ∈ K) {β : ι → X → ℝ} {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε) (hA : 0 ≤ A)
    (hlip : ∀ k ∈ s, ∀ p ∈ K, ∀ q ∈ K, |β k p - β k q| ≤ Real.sqrt (ρ + δ) * dist p q)
    (hSumLe24 : ∑ k ∈ s, β k (mean2 s x) ≤ (s.card : ℝ) * ε) (hβ : ∀ k ∈ s, A * ρ - ε ≤ β k (x k))
    {x' : X} (hx' : x' ∈ K) (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (mean2 s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  have hpos : 0 < ρ + δ := by linarith
  have hL : 0 < Real.sqrt (ρ + δ) := Real.sqrt_pos.2 hpos
  have hSqrtSumSq : Real.sqrt (ρ + δ) ^ 2 = ρ + δ := Real.sq_sqrt hpos.le
  rcases le_or_gt (2 * ε) (A * ρ) with ha | ha
  · have h := dist_sq_firstMoment_le_sub_sq hK hs hx hL hlip hSumLe24 hβ ha hD
    refine h.trans ?_
    rw [mul_pow, hSqrtSumSq, div_pow, hSqrtSumSq]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpos]
    nlinarith [mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hρ), mul_nonneg (mul_nonneg hA hA) (mul_nonneg hδ.le hδ.le),
      mul_nonneg (mul_nonneg hA hε) hδ.le, mul_nonneg hε hε]
  · have hr : 0 ≤ A * Real.sqrt (ρ + δ) := mul_nonneg hA hL.le
    have hB := closed_convex_set_closed_ball x' hr
    have hInterClosedBallProperty : ClosedConvexSet (K ∩ Metric.closedBall x' (A * Real.sqrt (ρ + δ))) :=
      hK.inter2 hB ⟨x', hx', Metric.mem_closedBall_self hr⟩
    have hm := firstMoment_mem_of_closedConvex hInterClosedBallProperty hs (fun k hk => ⟨hx k hk, by rw [Metric.mem_closedBall, dist_comm]; exact hD k hk⟩)
    have hd : dist (mean2 s x) x' ≤ A * Real.sqrt (ρ + δ) := hm.2
    have hMomentDistSqBound : dist (mean2 s x) x' ^ 2 ≤ (A * Real.sqrt (ρ + δ)) ^ 2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [mul_pow, hSqrtSumSq] at hMomentDistSqBound
    have : A * (A * ρ) ≤ A * (2 * ε) := mul_le_mul_of_nonneg_left ha.le hA
    nlinarith [mul_nonneg (mul_nonneg hA hA) hδ.le]

theorem place_dist_sq_firstMoment_le {𝔏 : Type} [CompleteValuedLattice 𝔏] (v : IndexSet 𝔏) [Nonempty v.T.toMeasuredLattice.X] {s : Finset ι}
    (hs : s.Nonempty) (c : ι → Filtration2 𝔏) (cm : Filtration2 𝔏) (x : ι → v.T.toMeasuredLattice.X)
    (hx : ∀ k ∈ s, x k ∈ v.B ∧ v.volume3 (x k) = 0) {ρ δ ε A : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hε : 0 ≤ ε)
    (hA : 0 ≤ A) (hc : ∀ k ∈ s, dist (c k) cm ≤ Real.sqrt (ρ + δ))
    (hSumLe24 : ∑ k ∈ s, (v.b (c k) (mean2 s x) - v.b cm (mean2 s x)) ≤ (s.card : ℝ) * ε)
    (hβ : ∀ k ∈ s, A * ρ - ε ≤ v.b (c k) (x k) - v.b cm (x k))
    {x' : v.T.toMeasuredLattice.X} (hx' : x' ∈ v.B ∧ v.volume3 x' = 0)
    (hD : ∀ k ∈ s, dist x' (x k) ≤ A * Real.sqrt (ρ + δ)) :
    dist (mean2 s x) x' ^ 2 ≤ 3 * A ^ 2 * δ + 4 * A * ε := by
  refine dist_sq_firstMoment_le_of_lip_sqrt (K := {n ∈ v.B | v.volume3 n = 0}) (β := fun k n => v.b (c k) n - v.b cm n)
    v.volume_level_set_convex hs hx hρ hδ hε hA ?_ hSumLe24 hβ hx' hD
  intro k hk p hp q hq
  have h := (v.center_properties (c k) cm).2.2.2.2 p q hp.2 hq.2
  have h2 : dist (c k).center2 cm.center2 ≤ Real.sqrt (ρ + δ) := (Filtration2.dist_truncation_le v.mass_eq_one _ _).trans (hc k hk)
  exact h.trans (mul_le_mul_of_nonneg_right h2 dist_nonneg)

end ZetaTheory.Local2.BarycenterBounds

end
