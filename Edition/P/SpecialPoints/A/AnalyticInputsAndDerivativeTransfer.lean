/- Reading edition
Bounds the analytic input exponent by a two-step Ackermann iterate and uses it with theta
coordinate estimates to prove the derivative transfer statement for the main height
argument.
-/

import P.SpecialPoints.A.AnalyticCompositionInputs
import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.A.AlgebraicHeightCalculus
import P.PureShimura.T.ThetaChartDerivativeTransfer
import P.PureShimura.W.WeakSpecialOrbitInvolutions
import P.PureShimura.C.ChartTranslationJacobianIdentity

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PureShimuraBounds2.Z.ThetaNormalization3
open PureShimura2 PureShimura2.Z PureShimura2.Z.wittDen PureShimura2.H Matrix Filter Topology Metric
open Siegel2.F (embed2)
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)

theorem exists_coordinate_bound_of_chart_change {D : Datum2} {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : FunctionalTranscendence.ThetaCoordinateChange D} {v₀ v₁ : smallCols c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (inverse_coordinate_bound : InverseCoordinateBound i c.N n)
    (hTheta25 : ∀ t r, hasFamilySizeWithAdvice D t → r = ε * thetaMonomialSum D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖embed2 θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => embed2 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖embed2 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => embed2 θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, HasBoundedDenominator D q α ∧ a * thetaMonomialSum D θ 𝒯 y ≤ thetaMonomialSum D θ 𝒯 (modularAction D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, hasFamilySizeWithAdvice D t →
    ∃ (α : SquareMatrix D.n ℚ) (i₀ : _), HasBoundedDenominator D q α ∧ (∀ j, ‖embed2 θ i₀ (modularAction D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : smallCols s → Fin s → smallCols s) (v : smallCols s → smallCols c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, DerivBounded A i (fun w' => embed2 θ i₀ (modularAction D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, DerivBounded A i (fun w' => v w' j - v₁ j) w x') ∧ thetaMonomialSum D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, hGSpec, -⟩ := PureShimura2.Z.Lattice5.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.mem_realSpan_top⟩ _ ⟨(c.bij.1 _ h₀).1, L.mem_realSpan_top⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [hGSpec, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, hRhoPos, hρ⟩ := eventually_nhds_iff_ball.1 (((PureShimura2.Z.Lattice5.chart_translation_jacobian D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, hRPos, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos hRhoPos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have hDRat : hasFamilySizeWithAdvice D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.basis_change_bijective_surjective d.1).1.1),
    L.realMatrix_mul_ad_eq_ad_mul d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, hTwoPowLeAck, hFourSmulMem, hQuinticRel⟩ := hTheta25 _ _ (Lattice5.familySize_mul (Lattice5.familySize_mul hDRat ht) g1) rfl
  have E := theta_size_pos b (hDRat.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 hTwoPowLeAck hFourSmulMem hQuinticRel
  refine ⟨α, i₀, d, p2, fun s A v w x hA hV e0 x1 hj => ?_⟩
  subst e0
  have o := hV.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (PureShimura2.Z.Lattice5.chart_translation_jacobian D c g g1 _ h).1.comp hV
  have hOneLePow : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div hRPos).2 (by linarith)), fun j => deriv_bound_of_eventuallyEq (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((inverse_coordinate_bound s A w _ r 1 _ hA hz hRPos r1 le_rfl hOneLePow).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (PureShimura2.Z.Lattice5.chart_translation_jacobian D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((inverse_coordinate_bound s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ hTwoPowLeAck (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (hFourSmulMem u z).trans' (norm_le_pi_norm _ (I j))) hQuinticRel fun j => deriv_bound_of_eventuallyEq (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, modularAction]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, modularAction]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem exists_analytic_inputs_exponent_le {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, InverseCoordinateBound i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ AlgebraicHeight.scale2^[2] w := fun w =>
    ⟨_, AlgebraicHeight.square_le_bound w, AlgebraicHeight.factorial_le_tensorPow w, AlgebraicHeight.square_le_bound _⟩
  refine ⟨_, (finalCost (p := AlgebraicHeight.scale2^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, inverse_coordinate_bound i N⟩
  iterate 2
    obtain ⟨u, k1_2, k2, hLower8⟩ := k w
    exact le_trans (by nlinarith) hLower8
  rw [← Function.iterate_mul, A_succ]
  exact (AlgebraicHeight.iterate_tensorPow_le_ack_four _ _).trans (ack_le_ack (by omega) (ad_cube_zero_real_cast (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem derivative_transfer_holds : DerivativeTransferBound := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have hSzSpec := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, hTheta25⟩ := I.hTheta25
  obtain ⟨n, hNBound, inverse_coordinate_bound⟩ := exists_analytic_inputs_exponent_le (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, hQLe, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := exists_coordinate_bound_of_chart_change (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 inverse_coordinate_bound hTheta25 dep
  refine ⟨q, _, B, q0, le_iterate_succ_of_le_A_nine g (le_trans (ad_cube_zero_real_cast ?_) (A_mono_left (by omega) _)), hB⟩
  have l := le_ack_iterate2 2 (R + i + m)
  have k := (scale2 (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((A_succ 2 _).ge.trans (A_le_of_ground_relation g (by omega) _))
  have k1_2 : n * (n * m) ≤ _ := Nat.mul_le_mul hNBound (Nat.mul_le_mul hNBound ((Nat.le_add_left m _).trans l))
  have k2 := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) k1_2
  generalize A 2 (R + i + m) = u at *
  have hLower8 : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have hQLeIter : q ≤ F^[2] (R + i + m) := hQLe.trans (g.mono (by omega))
  have hFLeIter : F (R + i + m) ≤ F^[2] (R + i + m) := iterate_mono_left g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end PureShimuraBounds2.Z.ThetaNormalization3
