/- Reading edition
Combines eventual bounds on group translates with local section and holomorphic
convergence results to establish the directional derivative limit step.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology Metric

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec)

variable {n : ℕ} {X Z G : Type} [Group G] [MulAction G Z]

private def translatedLimit (u : Filter ℕ) (k : ℕ → G) (s : ℕ → Z → ℂ) (z : Z) : ℂ :=
  limUnder u fun j => s j (k j • z)

private theorem tendsto_translatedLimit {U : BranchedDomain X n} {π : Z → X} {L : X → ℝ} {C : ℝ} {s : ℕ → Z → ℂ}
    (hb : ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ‖s j (k • z)‖ ^ 2 ≤ C * Real.exp (L (π z)))
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (k : ℕ → G) {z : Z} (hz : π z ∈ U.Ω) :
    Tendsto (fun j => s j (k j • z)) u (𝓝 (translatedLimit u k s z)) := by
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) (Real.sqrt (C * Real.exp (L (π z))))).ultrafilter_le_nhds
    (u.map fun j => s j (k j • z)) (by
      rw [Ultrafilter.coe_map]
      refine tendsto_principal.2 (Filter.Eventually.mono (hu hb) fun j hj => ?_)
      rw [mem_closedBall_zero_iff, ← abs_norm]
      exact Real.abs_le_sqrt (hj (k j) z hz))
  exact tendsto_nhds_limUnder ⟨a, by rw [Tendsto, ← Ultrafilter.coe_map]; exact ha⟩

variable [TopologicalSpace X] [TopologicalSpace Z]

private theorem holomorphic_translatedLimit_on_section (hF : PrincipalCoverLocalSections) (hM : LocallyBoundedHolomorphicLimit) {U : BranchedDomain X n} {π : Z → X}
    {L : X → ℝ} {C : ℝ} {s : ℕ → Z → ℂ} (hU : U.IsFiniteCover) (hπ : IsPrincipalCoverOn G π U.Ω) (hL : ContinuousOn L U.Ω)
    (hs : ∀ j, (U.pull π).IsRegularAlong (s j))
    (hb : ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ‖s j (k • z)‖ ^ 2 ≤ C * Real.exp (L (π z)))
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (k : ℕ → G) {O : Set (ComplexVec n)} {σ : ComplexVec n → Z}
    (hσ : (U.pull π).IsLocalSection O σ) :
    DifferentiableOn ℂ (translatedLimit u k s ∘ σ) O ∧
      TendstoLocallyUniformlyOn (fun j ξ => s j (k j • σ ξ)) (translatedLimit u k s ∘ σ) u O := by
  have hFSpec := (hF n X Z G U π hU hπ).2.1 O σ hσ
  have hmem : ∀ ξ ∈ O, π (σ ξ) ∈ U.Ω := fun ξ hξ => (hσ.2.2 ξ hξ).1
  have hcont : ContinuousOn (fun ξ => L (π (σ ξ))) O := hL.comp hFSpec.1.2.1 fun ξ hξ => hmem ξ hξ
  refine hM n O u _ _ (Ultrafilter.neBot u) hσ.1 (fun j => hs j O _ (hFSpec.2.1 (k j))) ?_ ?_
  · intro y hy
    have hEventually : ∀ᶠ ξ in 𝓝 y, ξ ∈ O ∧ L (π (σ ξ)) < L (π (σ y)) + 1 := by
      filter_upwards [hσ.1.mem_nhds hy,
        (hcont.continuousAt (hσ.1.mem_nhds hy)).eventually (gt_mem_nhds (lt_add_one _))] with ξ h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hEventually
    refine ⟨r, hr, Real.sqrt (|C| * Real.exp (L (π (σ y)) + 1)), ?_⟩
    filter_upwards [hu hb] with j hj ξ hξ
    obtain ⟨hBallLeft, hBallBound3⟩ := hball ξ hξ
    rw [← abs_norm]
    refine Real.abs_le_sqrt ?_
    calc ‖s j (k j • σ ξ)‖ ^ 2 ≤ C * Real.exp (L (π (σ ξ))) := hj _ _ (hmem ξ hBallLeft)
      _ ≤ |C| * Real.exp (L (π (σ y)) + 1) :=
        mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 hBallBound3.le) (Real.exp_pos _).le (abs_nonneg C)
  · intro y hy
    exact tendsto_translatedLimit hb u hu k (hmem y hy)

theorem directional_derivative_limit_step : ArithmeticFoundationsFromHolomorphicLimits := by
  intro _ hF hM n X Z G _ _ _ _ U π L K C c s hU hπ hL hK hc hs hA hLast
  have hb : ∀ᶠ j in atTop, ∀ (k : G) z, π z ∈ U.Ω → ‖s j (k • z)‖ ^ 2 ≤ C * Real.exp (L (π z)) :=
    (hA {1}).mono fun j hj k z hz => by simpa using hj k z hz
  have := Filter.frequently_iff_neBot.1 hLast
  let u : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {j | ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖})
  have hu : (u : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hS : ∀ᶠ j in (u : Filter ℕ), ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖ :=
    Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  obtain ⟨j₀, z₀, -⟩ := hS.exists
  have : Nonempty Z := ⟨z₀⟩
  choose! w hw using fun j (hj : ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K ∧ c ≤ ‖s j z‖) => hj
  have hSEventually := hS.mono fun j hj => hw j hj
  obtain ⟨pZero, hpZeroMem, hClusterPt⟩ := hK.1.ultrafilter_le_nhds (u.map fun j => U.p (π (w j))) (by
    rw [Ultrafilter.coe_map]
    exact tendsto_principal.2 (hSEventually.mono fun j hj => hj.2.1))
  have hlim : Tendsto (fun j => U.p (π (w j))) u (𝓝 pZero) := by
    rw [Tendsto, ← Ultrafilter.coe_map]; exact hClusterPt
  have hopen : IsOpen {ξ : ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen pZero (hK.2 pZero hpZeroMem)
  obtain ⟨τ, hτ, hbij⟩ := (hF n X Z G U π hU hπ).1 (ball pZero r) isOpen_ball (convex_ball pZero r)
    fun ξ hξ => hball hξ
  have hEventuallyBall : ∀ᶠ j in (u : Filter ℕ), U.p (π (w j)) ∈ ball pZero r :=
    hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))
  obtain ⟨i₀, hi₀⟩ : ∃ i, ∀ᶠ j in (u : Filter ℕ), π (τ i (U.p (π (w j)))) = π (w j) := by
    refine Ultrafilter.eventually_exists_iff.1 ?_
    filter_upwards [hSEventually, hEventuallyBall] with j hj hAlive
    obtain ⟨i, -, hi⟩ := (hbij _ hAlive).surjOn (show π (w j) ∈ U.stableLead _ from ⟨hj.1, rfl⟩)
    exact ⟨i, hi⟩
  choose! k hk using fun j (h : π (τ i₀ (U.p (π (w j)))) = π (w j) ∧ U.p (π (w j)) ∈ ball pZero r) =>
    (hπ.trans _ _ ((hτ i₀).2.2 _ h.2).1 h.1.symm).exists
  obtain ⟨hdiff, hunif⟩ := holomorphic_translatedLimit_on_section hF hM hU hπ hL hs hb u hu k (hτ i₀)
  refine ⟨translatedLimit u k s, ⟨fun O σ hσ => (holomorphic_translatedLimit_on_section hF hM hU hπ hL hs hb u hu k hσ).1,
    max C 0, fun x hx A hAx => ?_⟩, τ i₀ pZero, ((hτ i₀).2.2 pZero (mem_ball_self hr)).1, fun h0 => ?_⟩
  · classical
    rcases A.eq_empty_or_nonempty with rfl | ⟨z₁, hz₁⟩
    · simp only [Finset.sum_empty]
      exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
    have hx₁ : π z₁ = x := hAx z₁ hz₁
    have hPiMem9 : π z₁ ∈ U.Ω := by rwa [hx₁]
    choose! g hg using fun z (hz : z ∈ A) => (hπ.trans z₁ z hPiMem9 ((hAx z hz).trans hx₁.symm)).exists
    have hinj : Set.InjOn g A := fun z hz z' hz' h => by rw [← hg z hz, ← hg z' hz', h]
    have htend : Tendsto (fun j => ∑ z ∈ A, ‖s j (k j • z)‖ ^ 2) u
        (𝓝 (∑ z ∈ A, ‖translatedLimit u k s z‖ ^ 2)) :=
      tendsto_finsetSum _ fun z hz =>
        ((tendsto_translatedLimit hb u hu k (show π z ∈ U.Ω by rw [hAx z hz]; exact hx)).norm).pow 2
    have hle : ∀ᶠ j in (u : Filter ℕ), ∑ z ∈ A, ‖s j (k j • z)‖ ^ 2 ≤ C * Real.exp (L x) := by
      filter_upwards [hu (hA (A.image g))] with j hj
      calc ∑ z ∈ A, ‖s j (k j • z)‖ ^ 2 = ∑ h ∈ A.image g, ‖s j ((k j * h) • z₁)‖ ^ 2 := by
            rw [Finset.sum_image hinj]
            exact Finset.sum_congr rfl fun z hz => by rw [mul_smul, hg z hz]
        _ ≤ C * Real.exp (L (π z₁)) := hj (k j) z₁ hPiMem9
        _ = C * Real.exp (L x) := by rw [hx₁]
    exact (le_of_tendsto htend hle).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hTendsto : Tendsto (fun j => U.p (π (w j))) u (𝓝[ball pZero r] pZero) :=
      tendsto_nhdsWithin_iff.2 ⟨hlim, hEventuallyBall⟩
    have hconv := hunif.tendsto_comp (hdiff.continuousOn.continuousWithinAt (mem_ball_self hr))
      (mem_ball_self hr) hTendsto
    have hLowerEventually : ∀ᶠ j in (u : Filter ℕ), c ≤ ‖s j (k j • τ i₀ (U.p (π (w j))))‖ := by
      filter_upwards [hSEventually, hi₀, hEventuallyBall] with j hj hji hAlive
      rw [hk j ⟨hji, hAlive⟩]
      exact hj.2.2
    have hc' : c ≤ ‖translatedLimit u k s (τ i₀ pZero)‖ := ge_of_tendsto hconv.norm hLowerEventually
    rw [h0, norm_zero] at hc'
    exact absurd hc' (not_le.2 hc)

end ArithmeticCore.MilnorWood2.Order
