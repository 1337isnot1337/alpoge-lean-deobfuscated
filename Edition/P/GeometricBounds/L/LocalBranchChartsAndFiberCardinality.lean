/- Reading edition
Constructs functions distinguishing local branches by their limits and uses the branch
charts and regular function hypotheses to count points in the central fiber.
-/

import P.GeometricBounds.B.BranchVanishingAndFiberDivisibility
import P.GeometricBounds.A.AnalyticExtensionAlongLocalBranches

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : WeightedPlaneAndMonicCoefficients k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}
  {β : ℂ} {ι : Type} [Fintype ι] {e : ι → ℕ} {σ : ι → ℂ → ℂ × ℂ} {r : ℝ}


theorem HasLocalBranchCharts.exists_local_indicator_limit (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x)
    (hM : RegularFunctionFacts) (i : ι) : ∃ y, Tendsto (fun s => x (σ i s) y) (𝓝[≠] 0) (𝓝 1) ∧
      ∀ j ≠ i, Tendsto (fun s => x (σ j s) y) (𝓝[≠] 0) (𝓝 0) := by
  classical
  choose G hG hGEq21 using fun j a => hE.exists_analytic_extension_at_zero H j (b a)
  let J : (Fin k → ℂ) →ₗ[ℂ] ((Σ j, Fin (e j)) → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun p a => iteratedDeriv p.2 (G p.1 a) 0)
  have hJDef : ∀ c p, J c p = iteratedDeriv p.2 (fun s => ∑ a, c a * G p.1 a s) 0 := fun c p => by
    rw [iteratedDeriv_fun_sum fun a _ => contDiffAt_const.mul (hG p.1 a).contDiffAt]
    simp [J, Matrix.mulVec, dotProduct, mul_comm]
  have han : ∀ (c : Fin k → ℂ) j, AnalyticAt ℂ (fun s => ∑ a, c a * G j a s) 0 := fun c j =>
    Finset.analyticAt_fun_sum _ fun a _ => analyticAt_const.mul (hG j a)
  have heq : ∀ (c : Fin k → ℂ) j, (fun s => ∑ a, c a * G j a s) =ᶠ[𝓝[≠] 0]
      fun s => ∑ a, c a * x (σ j s) (b a) := fun c j => by
    filter_upwards [eventually_all.2 (hGEq21 j)] with s hs
    simp only [hs]
  have hinj : Function.Injective J := (injective_iff_map_eq_zero J).2 fun c hc =>
    hE.projector_eq_zero_of_radius_lt H hM fun j => order_bound_of_derivs_eq_zero (han c j) (heq c j) fun m hm => by
      rw [← hJDef c ⟨j, m, hm⟩, hc, Pi.zero_apply]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hE.sum])).1 hinj
    (Pi.single ⟨i, 0, hE.index_pos i⟩ 1)
  have hlim : ∀ j, Tendsto (fun s => x (σ j s) (∑ a, c a • b a)) (𝓝[≠] 0) (𝓝 (J c ⟨j, 0, hE.index_pos j⟩)) := by
    intro j
    rw [hJDef, iteratedDeriv_zero]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact ((han c j).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq c j)
  refine ⟨∑ a, c a • b a, by simpa [hc] using hlim i, fun j hj => ?_⟩
  have := hlim j
  rwa [hc, Pi.single_eq_of_ne fun h => hj (congrArg Sigma.fst h)] at this

private theorem order_bound_pow_of_le {F : ℂ → ℂ} (hF : Count2.orderBoundAtZero F (1 : ℕ)) {m n : ℕ} (h : m ≤ n) :
    Count2.orderBoundAtZero (fun s => F s ^ n) m := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨|c| ^ n, ?_⟩
  filter_upwards [hc, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) one_pos)] with s hs h1
  rw [zpow_natCast, pow_one] at hs
  rw [norm_pow, zpow_natCast]
  calc ‖F s‖ ^ n ≤ (|c| * ‖s‖) ^ n := by
        gcongr
        exact hs.trans (by gcongr; exact le_abs_self c)
    _ ≤ |c| ^ n * ‖s‖ ^ m := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (norm_nonneg s) (mem_closedBall_zero_iff.1 h1) h) (by positivity)

theorem HasLocalBranchCharts.fiber_ncard_of_separable (hE : HasLocalBranchCharts u Δ β e σ r) (H : RegularPlaneModel φ f b u Δ x) (hM : RegularFunctionFacts) :
    (periodPoints2 φ β).ncard = Fintype.card ι := by
  choose p hp hlim using hE.exists_periodPoint_tendsto H
  have hinj : Function.Injective p := fun i j hij => by_contra fun hNonzero => by
    obtain ⟨y, h1, h0⟩ := hE.exists_local_indicator_limit H hM i
    exact one_ne_zero ((tendsto_nhds_unique h1 (hlim i y)).trans
      (hij ▸ tendsto_nhds_unique (hlim j y) (h0 j (Ne.symm hNonzero))))
  have hrange : range p = periodPoints2 φ β := by
    refine (range_subset_iff.2 hp).antisymm fun q hq => by_contra fun hNonzero => ?_
    obtain ⟨y, h1, h0⟩ := exists_separator_of_finite (finite_range p) hNonzero
    obtain ⟨y', hy'⟩ := hE.exists_factor_of_vanishing_limits H hM (y := y ^ k) fun i => by
      obtain ⟨G, hG, hGEq21⟩ := hE.exists_analytic_extension_at_zero H i y
      have hGZero : G 0 = 0 := (tendsto_nhds_unique
        ((hG.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hGEq21) (hlim i y)).trans (h0 _ ⟨i, rfl⟩)
      simp only [map_pow]
      exact order_bound_pow_of_le (order_bound_of_derivs_eq_zero hG hGEq21 (n := 1) fun m hm => by
        rwa [Nat.lt_one_iff.1 hm, iteratedDeriv_zero])
        (hE.sum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    have := congrArg q hy'
    rw [map_pow, h1, one_pow, map_mul, map_sub, AlgHom.commutes, show q φ = β from hq] at this
    simp at this
  rw [← hrange, ncard_range_of_injective hinj, Nat.card_eq_fintype_card]

end ArithmeticCore.MilnorWood2.LaurentBasics
