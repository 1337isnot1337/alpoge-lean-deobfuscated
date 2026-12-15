import RationalAbc.ProjectiveInterpolation

/-!
# Extending the estimate away from the interpolation nodes

The finite estimate compares a section at stage k with a test point
realized at that same stage. Given an arbitrary test point, approximate
it along a cofinal sequence of stages. The sections still converge on
this sequence, and both sides of the estimate pass to the limit.

The arguments below are independent of any completed
`ProjectiveInterpolation` record, so the last lemma can supply its
`off_nodes` field.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open Filter Topology RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

variable {K X Y C : Type} [MetricSpace X] [MetricCone X] [MetricSpace Y] [MetricCone Y]

-- Project 11 · P.M41177 · lines 52–56
-- Project 11 · P.M25508 · lines 92–97
omit [MetricCone Y] in
/-- Choose a test within 1/(n+1) at some stage f n ≥ n. -/
theorem dense_sequence (realize : ℕ → C → Y)
    (dense : ∀ y : Y, ∀ {ε : ℝ}, 0 < ε → ∀ k : ℕ, ∃ f ≥ k, ∃ c, dist y (realize f c) ≤ ε)
    (y : Y) : ∃ (f : ℕ → ℕ) (c : ℕ → C), Tendsto f atTop atTop ∧
      Tendsto (fun n => realize (f n) (c n)) atTop (𝓝 y) := by
  choose f hf c hc using fun n : ℕ => dense y (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n))
    tendsto_one_div_add_atTop_nhds_zero_nat

variable (probe : OnePoint K → X → Y → ℝ)
  -- Project 11 · P.M77331 · lines 26–37
  (probe_sub : ∀ v x x' y, probe v x y - probe v x' y ≤ dist x x' * coneNorm y)
  (probe_sub_right : ∀ v x y y', probe v x y - probe v x y' ≤ coneNorm x * dist y y')

-- Project 11 · P.M41737 · lines 16–35
include probe_sub probe_sub_right in
theorem probe_tendsto (v : OnePoint K) {x : ℕ → X} {u : X} {y : ℕ → Y} {w : Y}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 w)) :
    Tendsto (fun i => probe v (x i) (y i)) atTop (𝓝 (probe v u w)) := by
  have bound (a b : X) (c d : Y) :
      probe v a c - probe v b d ≤ dist a b * coneNorm c + coneNorm b * dist c d := by
    linarith [probe_sub v a b c, probe_sub_right v b c d]
  have up : Tendsto (fun i => probe v u w + (dist (x i) u * coneNorm (y i) + coneNorm u * dist (y i) w)) atTop
      (𝓝 (probe v u w + (dist u u * coneNorm w + coneNorm u * dist w w))) := by
    unfold coneNorm
    exact (((hx.dist tendsto_const_nhds).mul (hy.dist tendsto_const_nhds)).add
      ((hy.dist tendsto_const_nhds).const_mul _)).const_add _
  have low : Tendsto (fun i => probe v u w - (dist u (x i) * coneNorm w + coneNorm (x i) * dist w (y i))) atTop
      (𝓝 (probe v u w - (dist u u * coneNorm w + coneNorm u * dist w w))) := by
    unfold coneNorm
    exact (((tendsto_const_nhds.dist hx).mul_const _).add
      ((hx.dist tendsto_const_nhds).mul (tendsto_const_nhds.dist hy))).const_sub _
  simp only [dist_self, zero_mul, mul_zero, add_zero, sub_zero] at up low
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le low up
    (fun i => by linarith [bound u (x i) w (y i)]) fun i => by linarith [bound (x i) u (y i) w]

-- Project 11 · P.M41177 · lines 64–68
private theorem eval_scaled_tendsto (evaluate : OnePoint K → Y → X)
    (eval_norm : ∀ v y, coneNorm (evaluate v y) = coneNorm y)
    (eval_inner : ∀ v y y', coneInner y y' ≤ coneInner (evaluate v y) (evaluate v y'))
    (v : OnePoint K) (a : ℝ≥0) {y : ℕ → Y} {w : Y} (hy : Tendsto y atTop (𝓝 w)) :
    Tendsto (fun i => a • evaluate v (y i)) atTop (𝓝 (a • evaluate v w)) := by
  have nonexp (z : Y) : dist (evaluate v z) (evaluate v w) ≤ dist z w := by
    apply le_of_sq_le_sq _ dist_nonneg
    rw [dist_sq_eq, dist_sq_eq, eval_norm, eval_norm]
    linarith [eval_inner v z w]
  apply tendsto_iff_dist_tendsto_zero.2
  have h := (tendsto_iff_dist_tendsto_zero.1 hy).const_mul (a : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) h
  rw [MetricCone.dist_smul]
  exact mul_le_mul_of_nonneg_left (nonexp _) a.coe_nonneg

-- Project 11 · P.M25508 · lines 41–44
-- Project 11 · P.M25508 · lines 80–90
-- Project 11 · P.M25508 · lines 99–107
-- Project 11 · P.M81457 · lines 23–31
-- Project 11 · P.M81457 · lines 64–66
include probe_sub probe_sub_right in
/-- A convergent family of sections and a dense supply of finite tests
suffice. The finite estimate must hold for tests at the section's own stage. -/
theorem off_nodes_of_density (evaluate : OnePoint K → Y → X)
    (eval_norm : ∀ v y, coneNorm (evaluate v y) = coneNorm y)
    (eval_inner : ∀ v y y', coneInner y y' ≤ coneInner (evaluate v y) (evaluate v y'))
    (sectionOf : Finset (OnePoint K) → (OnePoint K → X) → Y)
    (stage : Finset (OnePoint K) → (OnePoint K → X) → ℕ → Y)
    (limit : ∀ N z, Tendsto (stage N z) atTop (𝓝 (sectionOf N z)))
    (realize : ℕ → C → Y)
    (dense : ∀ y : Y, ∀ {ε : ℝ}, 0 < ε → ∀ k : ℕ, ∃ f ≥ k, ∃ c, dist y (realize f c) ≤ ε)
    (finite_test : ∀ (N : Finset (OnePoint K)) z, 2 ≤ N.card → ∀ v, v ∉ N → ∀ ξ : ℝ≥0,
      (N.card : ℝ) - 2 ≤ ξ → ξ ≠ 0 → ∀ k c, coneInner (stage N z k) (realize k c) / ξ ≤
        probe v (ξ⁻¹ • evaluate v (stage N z k)) (realize k c)) :
    ∀ (N : Finset (OnePoint K)) z, 2 ≤ N.card → ∀ v, v ∉ N → ∀ ξ : ℝ≥0, (N.card : ℝ) - 2 ≤ ξ → ξ ≠ 0 →
      ∀ y, coneInner (sectionOf N z) y / ξ ≤ probe v (ξ⁻¹ • evaluate v (sectionOf N z)) y := by
  intro N z hN v hv ξ hξ h0 y
  obtain ⟨f, c, hf, hc⟩ := dense_sequence realize dense y
  have hs := (limit N z).comp hf
  have hp : Tendsto (fun i => coneInner (stage N z (f i)) (realize (f i) (c i))) atTop
      (𝓝 (coneInner (sectionOf N z) y)) := by
    unfold coneInner coneNorm
    exact ((((hs.dist tendsto_const_nhds).pow 2).add
      ((hc.dist tendsto_const_nhds).pow 2)).sub ((hs.dist hc).pow 2)).div_const _
  have hx := eval_scaled_tendsto evaluate eval_norm eval_inner v ξ⁻¹ hs
  exact le_of_tendsto_of_tendsto' (hp.div_const _) (probe_tendsto probe probe_sub probe_sub_right v hx hc)
    fun i => finite_test N z hN v hv ξ hξ h0 (f i) (c i)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
