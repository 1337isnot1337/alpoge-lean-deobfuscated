/- Reading edition
Shows that nearby fiber points approximate central fiber points on finite sets of
functions, and that every central point is approximated along nearby fibers of full
cardinality.
-/

import P.GeometricBounds.P.PolynomialBasisGrowthAndNoetherianity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ : A} {b : Fin k → A}

private theorem IsPolyBasis.exists_periodPoint_limit_of_ultrafilter (hb : IsPolyBasis φ b) {β : ℂ} (U : Ultrafilter (A →ₐ[ℂ] ℂ))
    (hU : Tendsto (fun w : A →ₐ[ℂ] ℂ => w φ) U (𝓝 β)) :
    ∃ x ∈ periodPoints2 φ β, ∀ y, Tendsto (fun w : A →ₐ[ℂ] ℂ => w y) U (𝓝 (x y)) := by
  have hl : ∀ y, ∃ c, Tendsto (fun w : A →ₐ[ℂ] ℂ => w y) U (𝓝 c) := fun y => by
    obtain ⟨C, N, hC, h⟩ := hb.card_weightLevel_sqrt_growth y
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) (C * (1 + (‖β‖ + 1) ^ 2) ^ N)).ultrafilter_le_nhds
      (U.map fun w => w y) (le_principal_iff.2 (mem_map.2 ((hU.norm.eventually
        (eventually_le_nhds (lt_add_one ‖β‖))).mono fun w hw => mem_closedBall_zero_iff.2 ((h w).trans (by gcongr)))))
    exact ⟨c, hc⟩
  choose x hx using hl
  have hc : ∀ c : ℂ, x (algebraMap ℂ A c) = c := fun c =>
    tendsto_nhds_unique (hx _) (tendsto_const_nhds.congr fun w => (w.commutes c).symm)
  refine ⟨⟨⟨⟨⟨x, by simpa only [map_one] using hc 1⟩, fun y z => ?_⟩, by simpa only [map_zero] using hc 0,
    fun y z => ?_⟩, hc⟩, tendsto_nhds_unique (hx φ) hU, hx⟩
  · exact tendsto_nhds_unique (hx _) (by simpa only [map_mul] using (hx y).mul (hx z))
  · exact tendsto_nhds_unique (hx _) (by simpa only [map_add] using (hx y).add (hx z))

private theorem IsPolyBasis.exists_fiber_product_poly (hb : IsPolyBasis φ b) (y : A) : ∃ N : ℂ[X],
    (∀ x : A →ₐ[ℂ] ℂ, x y = 0 → N.eval (x φ) = 0) ∧ ∀ (T : ℂ) (w : Fin k → A →ₐ[ℂ] ℂ), Function.Injective w →
      (∀ i, w i ∈ periodPoints2 φ T) → N.eval T = ∏ i, w i y := by
  obtain ⟨M, hM⟩ := hb.exists_matrix_expansion fun a => y * b a
  refine ⟨M.det, fun x h₀ => ?_, fun T w hw hT => mul_right_cancel₀ (hb.det_eval_basis_ne_zero hw hT) ?_⟩
  · have hx : x ∈ periodPoints2 φ (x φ) := rfl
    rw [← coe_evalRingHom, RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun a => x (b a), fun h₁ => ?_, funext fun a => ?_⟩
    · obtain ⟨q, hq, -⟩ := hb 1
      have h₂ := congrArg x hq
      rw [eval_polynomial_sum_on_fiber hx, map_one, Finset.sum_eq_zero fun a _ => by rw [show x (b a) = 0 from congrFun h₁ a, mul_zero]]
        at h₂
      exact one_ne_zero h₂
    · have h₂ := congrArg x (hM a)
      rw [eval_polynomial_sum_on_fiber hx, map_mul, h₀, zero_mul] at h₂
      exact h₂.symm
  · rw [← eval_det_eq_det_eval_mul hT hM, ← Matrix.det_mul_column]
    simp only [map_mul, Matrix.of_apply]

theorem IsPolyBasis.eventually_fiber_near_central_fiber (hb : IsPolyBasis φ b) (β : ℂ) {ι : Type} [Finite ι] (h : ι → A) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ T in 𝓝 β, ∀ w ∈ periodPoints2 φ T, ∃ x ∈ periodPoints2 φ β, ∀ a, ‖w (h a) - x (h a)‖ < ε := by
  refine eventually_comap.1 (mem_iff_ultrafilter.2 fun U hU => ?_)
  obtain ⟨x, hx, hl⟩ := hb.exists_periodPoint_limit_of_ultrafilter U (tendsto_iff_comap.2 hU)
  exact (eventually_all.2 fun a => (hl (h a)).eventually (ball_mem_nhds _ hε)).mono fun w hw =>
    ⟨x, hx, fun a => mem_ball_iff_norm.1 (hw a)⟩

theorem IsPolyBasis.eventually_full_fiber_approximates (hb : IsPolyBasis φ b) (hk : 0 < k) {β : ℂ} (hβ : (periodPoints2 φ β).Finite)
    {x : A →ₐ[ℂ] ℂ} (hx : x ∈ periodPoints2 φ β) {ι : Type} [Finite ι] (h : ι → A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in 𝓝 β, (periodPoints2 φ T).ncard = k → ∃ w ∈ periodPoints2 φ T, ∀ a, ‖w (h a) - x (h a)‖ < ε := by
  obtain ⟨y, hy, hy'⟩ := exists_separator_of_finite (hβ.subset (sdiff_subset (t := {x}))) (x := x) (by simp)
  obtain ⟨N, hN, hN'⟩ := hb.exists_fiber_product_poly (1 - y)
  have h₀ : N.eval β = 0 := (show x φ = β from hx) ▸ hN x (by rw [map_sub, map_one, hy, sub_self])
  have h₁ : ∀ᶠ T in 𝓝 β, ‖N.eval T‖ < (1 / 2) ^ k :=
    N.continuous.norm.continuousAt.eventually_lt continuousAt_const (by rw [h₀, norm_zero]; positivity)
  filter_upwards [h₁, hb.eventually_fiber_near_central_fiber β (fun o : Option ι => o.elim y h) (lt_min hε one_half_pos)]
    with T h₁ h₂ hT
  by_contra hn
  obtain ⟨w, hw, hr⟩ := exists_injective_fiber_enumeration hk hT
  have hm : ∀ i, w i ∈ periodPoints2 φ T := fun i => hr ▸ mem_range_self i
  refine h₁.not_ge ?_
  rw [hN' T w hw hm, norm_prod, ← Fin.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => one_half_pos.le) fun i _ => ?_
  obtain ⟨q, hq, hq'⟩ := h₂ _ (hm i)
  have hqNeX : q ≠ x := fun e => hn ⟨w i, hm i, fun a => e ▸ (hq' (some a)).trans_le (min_le_left _ _)⟩
  have h₃ : ‖w i y - q y‖ < 1 / 2 := (hq' none).trans_le (min_le_right _ _)
  have h₄ := norm_sub_norm_le (1 : ℂ) (w i y)
  rw [hy' q ⟨hq, hqNeX⟩, sub_zero] at h₃
  rw [map_sub, map_one]
  rw [norm_one] at h₄
  linarith

end ArithmeticCore.MilnorWood2.LaurentBasics
