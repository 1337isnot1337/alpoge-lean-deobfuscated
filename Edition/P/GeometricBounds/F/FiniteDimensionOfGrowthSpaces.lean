/- Reading edition
Proves sections of bounded growth vanishing to high order at a point are zero, and
combines this with mass bounds to show the m-th growth space is finite dimensional of
dimension at most degree·choose(m+n,n).
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace DimensionBound

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

omit [TopologicalSpace X] in
private theorem squareSum_single (f : X → ℂ) (x : X) : exists_lattice_matrix_factorization (fun _ : Unit => f) x = ‖f x‖ ^ 2 := by
  simp [exists_lattice_matrix_factorization, normSq2]

omit [TopologicalSpace X] in
private theorem finsum_le_ncard_mul {S : Set X} (hS : S.Finite) {g : X → ℝ} {c : ℝ} (h : ∀ x ∈ S, g x ≤ c) :
    ∑ᶠ x ∈ S, g x ≤ S.ncard * c := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS, Set.ncard_eq_toFinset_card S hS, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun x hx => h x (hS.mem_toFinset.1 hx)

omit [TopologicalSpace X] in
private theorem le_finsum_of_nonneg {S : Set X} (hS : S.Finite) {g : X → ℝ} (h : ∀ x, 0 ≤ g x) {x : X} (hx : x ∈ S) :
    g x ≤ ∑ᶠ x ∈ S, g x := by
  rw [finsum_mem_eq_finite_toFinset_sum g hS]
  exact Finset.single_le_sum (fun y _ => h y) (hS.mem_toFinset.2 hx)

private theorem max_div_mul_le_one_add {r t : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ht : 0 ≤ t) : max 1 (t / r) * r ≤ 1 + t := by
  rw [max_mul_of_nonneg _ _ hr.le, div_mul_cancel₀ _ hr.ne', one_mul]
  exact max_le (by linarith) (by linarith)

theorem eq_zero_of_high_order_vanishing (sh : BranchedDomainBasicProperties) (be : SectionGrowthBound) (hU : U.IsFiniteCover) {m : ℕ} {f : X → ℂ}
    (hf : f ∈ U.boundedStepPoints ((m : ℝ) • U.α)) {ξ : ComplexVec n} (hξ : MvPolynomial.eval ξ U.Δ ≠ 0) {C : ℝ}
    (h : ∀ᶠ ζ in 𝓝 ξ, ∀ x ∈ U.stableLead ζ, ‖f x‖ ≤ C * ‖ζ - ξ‖ ^ (m + 1)) : f = 0 := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h.and ((isOpen_polynomial_nonzero U.Δ).mem_nhds hξ))
  funext x
  by_cases hx : x ∈ U.Ω
  swap
  · exact hf.2.1 x hx
  set t := ‖U.p x - ξ‖ with ht
  set K := (U.indexWeight : ℝ) * C ^ 2 * (1 + t) ^ (2 * m) with hK
  have key : ∀ r, 0 < r → r < r₀ → r ≤ 1 → ‖f x‖ ^ 2 ≤ K * r ^ 2 := by
    intro r hr hr₁ hr₂
    have hb := be n X U Unit (fun _ => f) m ξ r (U.indexWeight * (C ^ 2 * r ^ (2 * m + 2))) hU (fun _ => hf) hr
      (fun ζ hζ => by
        obtain ⟨h₁, h₂⟩ := hball ζ (closedBall_subset_ball hr₁ hζ)
        refine ⟨h₂, ?_⟩
        rw [← (sh n X U hU).2.1 ζ h₂]
        refine finsum_le_ncard_mul (hU.2.2.2 ζ) fun y hy => ?_
        rw [squareSum_single]
        have h₃ : ‖ζ - ξ‖ ≤ r := mem_closedBall_iff_norm.1 hζ
        calc ‖f y‖ ^ 2 ≤ (|C| * r ^ (m + 1)) ^ 2 := by
              gcongr
              exact (h₁ y hy).trans (by gcongr; exact le_abs_self C)
          _ = C ^ 2 * r ^ (2 * m + 2) := by rw [mul_pow, sq_abs]; ring) (U.p x)
    have h₁ := le_finsum_of_nonneg (hU.2.2.2 (U.p x)) (g := exists_lattice_matrix_factorization fun _ : Unit => f) (fun y => sum_norm_sq_nonneg19 _)
      (x := x) ⟨hx, rfl⟩
    rw [squareSum_single] at h₁
    calc ‖f x‖ ^ 2 ≤ _ := h₁.trans hb
      _ = U.indexWeight * C ^ 2 * (max 1 (t / r) * r) ^ (2 * m) * r ^ 2 := by ring
      _ ≤ K * r ^ 2 := by
        have := max_div_mul_le_one_add hr hr₂ (norm_nonneg (U.p x - ξ))
        rw [hK]
        gcongr
  have lim : Tendsto (fun r : ℝ => K * r ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => K * r ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h₀ : ‖f x‖ ^ 2 ≤ 0 := by
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ one_pos)] with r hr
    exact key r hr.1 (hr.2.trans_le (min_le_left _ _)) (hr.2.le.trans (min_le_right _ _))
  simpa using le_antisymm h₀ (sq_nonneg _)

theorem finite_dim_growth_space_bound (sh : BranchedDomainBasicProperties) (measureFacts : MeasureAndSpanFacts) (be : SectionGrowthBound) (hInjective42 : JetVanishingFiniteCodim) (hU : U.IsFiniteCover) (m : ℕ) :
    Module.Finite ℂ (Submodule.span ℂ (U.boundedStepPoints ((m : ℝ) • U.α))) ∧
      dim (U.boundedStepPoints ((m : ℝ) • U.α)) ≤ U.indexWeight * (m + n).choose n := by
  obtain ⟨ξ, hξ⟩ := exists_eval_ne_zero_of_ne_zero hU.1
  have hA : ∀ f ∈ Submodule.span ℂ (U.boundedStepPoints ((m : ℝ) • U.α)), f ∈ U.boundedStepPoints ((m : ℝ) • U.α) := fun f hf => by
    rw [← (measureFacts n X U hU).2.2.1]
    exact hf
  obtain ⟨l, hl⟩ := hInjective42 n (m + 1) X U _ ξ hU hξ fun f hf => (hA f hf).1
  have inj : Function.Injective l := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    obtain ⟨C, hC⟩ := hl f hf
    exact Subtype.ext (eq_zero_of_high_order_vanishing sh be hU (hA f.1 f.2) hξ hC)
  refine ⟨Module.Finite.of_injective l inj, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective inj
  rwa [Module.finrank_fin_fun, show m + 1 + n - 1 = m + n by omega] at this

end DimensionBound

end ArithmeticCore.MilnorWood2.ChartCover2
