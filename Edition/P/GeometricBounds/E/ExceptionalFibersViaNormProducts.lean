/- Reading edition
Represents products of fiber norms locally through holomorphic ℓ² lifts and applies a
weighted zero bound to prove finiteness of exceptional fibers.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

section Local
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private def fiberNormProduct (C : BranchedDomain X 1) (π : Z → X) (s : Z → ℂ) (t : ℂ) : ℝ :=
  ∏ᶠ x ∈ C.stableLead (point2 t), √(fiberNormSq π s x)

private lemma exists_local_fiber_norm_lifts (hLiftedSection : CurveLiftedSectionFacts) (hL2Lift : HolomorphicL2Lift) {C : BranchedDomain X 1} {π : Z → X} {s : Z → ℂ}
    {L : X → ℝ} (hC : C.IsFiniteCover) (hP : IsPrincipalCoverOn G π C.Ω) (hS : HasWeightedFiberBound C π s L) (hLc : ContinuousOn L C.Ω)
    {t : ℂ} (ht : t ∉ discriminantZeros C) :
    ∃ O : Set ℂ, IsOpen O ∧ t ∈ O ∧ ∃ (y : Fin C.indexWeight → ℂ → X) (Φ : Fin C.indexWeight → ℂ → lp (fun _ : G => ℂ) 2),
      (∀ i, DifferentiableOn ℂ (Φ i) O) ∧ ∀ w ∈ O, BijOn (fun i => y i w) univ (C.stableLead (point2 w)) ∧
        (∀ i, ‖Φ i w‖ ^ 2 = fiberNormSq π s (y i w)) ∧ fiberNormProduct C π s w = ∏ i, ‖Φ i w‖ := by
  obtain ⟨-, hfin, hsplit, -, hLocalAux⟩ := hLiftedSection X Z G C π hC hP
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hsplit _ Metric.isOpen_ball (convex_ball t ε) hball
  have hTauAux := fun i => (hLocalAux _ (τ i) (hτ i)).2.2.2 s L hS hLc
  choose Φ hΦ hRootEq3 using fun i => hL2Lift G _ _ (hTauAux i).1
  refine ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hε, fun i w => π (τ i w), Φ, hΦ, fun w hw => ?_⟩
  have hnorm : ∀ i, ‖Φ i w‖ ^ 2 = fiberNormSq π s (π (τ i w)) := fun i => by
    rw [((hRootEq3 i) w hw).2, ((hTauAux i).2 w hw)]
  refine ⟨hbij w hw, hnorm, ?_⟩
  rw [fiberNormProduct, ← finprod_mem_eq_of_bijOn (f := fun i => √(fiberNormSq π s (π (τ i w)))) _ (hbij w hw)
    (fun i _ => rfl), finprod_mem_univ, finprod_eq_prod_of_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnorm i, Real.sqrt_sq (norm_nonneg _)]

end Local

private lemma exp_bound_of_log_inequality {q u l K : ℝ} {a D : ℕ} (hq : 0 < q) (hu : 0 < u)
    (h : l ≤ a * ((D + 1) * Real.log u - Real.log q) + K) :
    q ^ a * Real.exp l ≤ Real.exp K * u ^ (a * (D + 1)) := by
  rw [← Real.exp_log (pow_pos hq a), ← Real.exp_log (pow_pos hu (a * (D + 1))), ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.log_pow, Real.log_pow]
  push_cast
  nlinarith [h]

theorem exceptional_fibers_from_zero_bound : ExceptionalFibersFromZeroBound := by
  intro hBase hLiftedSection hL2Lift hAux X Z G _ _ _ _ C π s L hC hP hL hS hExistsT2
  obtain ⟨⟨Q, hQMem, hQ⟩, -⟩ := hLiftedSection X Z G C π hC hP
  obtain ⟨-, -, -, -, -, -, -, -, hBoundAux⟩ := hBase.hData27 1 X C hC
  obtain ⟨hLc, a, K, hK⟩ := hBoundAux L hL
  obtain ⟨C₀, hC₀⟩ := hS.2
  have hroots : ∀ t, t ∉ discriminantZeros C ↔ Q.eval t ≠ 0 := fun t => by simp only [discriminantZeros, Set.mem_ofPred_eq, hQ]
  have hFiberSumLe : ∀ x ∈ C.Ω, ∀ A : Finset (π ⁻¹' {x}), ∑ z ∈ A, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro x hx A
    have h := hC₀ x hx (A.map (Function.Embedding.subtype _)) (by
      intro z hz
      obtain ⟨w, -, rfl⟩ := Finset.mem_map.1 hz
      exact w.2)
    simpa [Finset.sum_map] using h
  have hsum : ∀ x ∈ C.Ω, Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 :=
    fun x hx => summable_of_sum_le (fun _ => sq_nonneg _) (hFiberSumLe x hx)
  have hFiberSizeLe : ∀ x ∈ C.Ω, fiberNormSq π s x ≤ C₀ * Real.exp (L x) :=
    fun x hx => Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) (hFiberSumLe x hx)
  have hFiberSizePos : ∀ x ∈ C.Ω, ∀ z, π z = x → s z ≠ 0 → 0 < fiberNormSq π s x := fun x hx z hz hs =>
    (hsum x hx).tsum_pos (fun _ => sq_nonneg _) ⟨z, hz⟩ (by positivity)
  have hFiberSizeZero : ∀ x, (∀ z, π z = x → s z = 0) → fiberNormSq π s x = 0 := by
    intro x h
    have h0 : (fun z : π ⁻¹' {x} => ‖s z‖ ^ 2) = 0 := funext fun z => by simp [h z z.2]
    simp only [fiberNormSq, h0]
    exact tsum_zero
  have hn : ∀ t : ℂ, normSq2 (point2 t) = ‖t‖ ^ 2 := fun t => by simp [normSq2, point2]
  have key := fun t (ht : Q.eval t ≠ 0) => exists_local_fiber_norm_lifts hLiftedSection hL2Lift hC hP hS hLc ((hroots t).2 ht)
  refine (hAux Q (fiberNormProduct C π s) (a * C.indexWeight) (a * (C.Δ.totalDegree + 1) * C.indexWeight)
    ((|C₀| * Real.exp K) ^ C.indexWeight) hQMem ?_ ?_ ?_).subset ?_
  · intro t ht
    obtain ⟨O, hO, htMem14, y, Φ, hΦ, hw⟩ := key t ht
    have hONhds2 : O ∈ 𝓝 t := hO.mem_nhds htMem14
    have hcont : ContinuousAt (fun w => ∏ i, ‖Φ i w‖) t :=
      (continuousOn_finsetProd _ fun i _ => (hΦ i).continuousOn.norm).continuousAt hONhds2
    exact (hcont.congr (eventually_of_mem hONhds2 fun w hw' => ((hw w hw').2.2).symm)).continuousWithinAt
  · intro t ht
    obtain ⟨O, hO, htMem14, y, Φ, hΦ, hw⟩ := key t ht
    obtain ⟨hbij, hnorm, hN⟩ := hw t htMem14
    have hONhds2 : O ∈ 𝓝 t := hO.mem_nhds htMem14
    refine ⟨?_, ?_, ?_⟩
    · have hEvalPos2 : 0 < ‖Q.eval t‖ := norm_pos_iff.2 ht
      have hu : 0 < 1 + ‖t‖ ^ 2 := by positivity
      have hNormBound : ∀ i, ‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2 ≤
          |C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1)) := by
        intro i
        obtain ⟨hx, hpx⟩ := hbij.mapsTo (mem_univ i)
        have hpEq : C.p (y i t) = point2 t := hpx
        have hKx : L (y i t) ≤ a * ((C.Δ.totalDegree + 1) * Real.log (1 + ‖t‖ ^ 2) - Real.log ‖Q.eval t‖) + K := by
          have := hK (y i t) hx
          simpa only [BranchedDomain.α, hpEq, hn, ← hQ] using this
        have h2 := exp_bound_of_log_inequality hEvalPos2 hu hKx
        rw [hnorm i]
        calc ‖Q.eval t‖ ^ a * fiberNormSq π s (y i t) ≤ ‖Q.eval t‖ ^ a * (|C₀| * Real.exp (L (y i t))) := by
              gcongr
              exact (hFiberSizeLe _ hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
          _ = |C₀| * (‖Q.eval t‖ ^ a * Real.exp (L (y i t))) := by ring
          _ ≤ |C₀| * (Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) := by gcongr
          _ = _ := by ring
      calc ‖Q.eval t‖ ^ (a * C.indexWeight) * fiberNormProduct C π s t ^ 2 = ∏ i, (‖Q.eval t‖ ^ a * ‖Φ i t‖ ^ 2) := by
            rw [hN, Finset.prod_mul_distrib, Fin.prod_const, ← pow_mul, Finset.prod_pow]
        _ ≤ ∏ _i : Fin C.indexWeight, (|C₀| * Real.exp K * (1 + ‖t‖ ^ 2) ^ (a * (C.Δ.totalDegree + 1))) :=
            Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hNormBound i
        _ = _ := by rw [Fin.prod_const, mul_pow, ← pow_mul]
    · choose ℓ hℓ hLineTendsto2 using fun i => exists_dual_vector'' ℂ (Φ i t)
      refine ⟨fun w => ∏ i, ℓ i (Φ i w), ?_, ?_, ?_⟩
      · have hd : DifferentiableOn ℂ (∏ i, fun w => ℓ i (Φ i w)) O :=
          DifferentiableOn.finsetProd fun i _ => (ℓ i).differentiable.comp_differentiableOn (hΦ i)
        have he : (∏ i, fun w => ℓ i (Φ i w)) = fun w => ∏ i, ℓ i (Φ i w) := by
          ext w
          simp [Finset.prod_apply]
        exact (he ▸ hd).analyticAt hONhds2
      · simp only [norm_prod, hLineTendsto2, hN]
        exact Finset.prod_congr rfl fun i _ => by simp
      · filter_upwards [hONhds2] with w hw'
        rw [(hw w hw').2.2, norm_prod]
        exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          ((ℓ i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hℓ i))
    · intro h0
      rw [hN] at h0
      obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h0
      have hPhiZero : Φ i t = 0 := norm_eq_zero.1 hi
      obtain ⟨c, hc⟩ := ((hΦ i).differentiableAt hONhds2).hasFDerivAt.isBigO_sub.bound
      have hEventuallyLt : ∀ᶠ w in 𝓝 t, ∀ j, ‖Φ j w‖ < ‖Φ j t‖ + 1 := eventually_all.2 fun j =>
        ((hΦ j).differentiableAt hONhds2).continuousAt.norm.eventually_lt continuousAt_const (lt_add_one _)
      refine ⟨c * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1), ?_⟩
      filter_upwards [hONhds2, hc, hEventuallyLt] with w hw' hNormBound53 hFactorLt2
      rw [hPhiZero, sub_zero] at hNormBound53
      rw [(hw w hw').2.2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      calc ‖Φ i w‖ * ∏ j ∈ Finset.univ.erase i, ‖Φ j w‖
          ≤ (c * ‖w - t‖) * ∏ j ∈ Finset.univ.erase i, (‖Φ j t‖ + 1) :=
            mul_le_mul hNormBound53 (Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => (hFactorLt2 j).le)
              (Finset.prod_nonneg fun j _ => norm_nonneg _) ((norm_nonneg _).trans hNormBound53)
        _ = _ := by ring
  · obtain ⟨t, ht, htSpec⟩ := hExistsT2
    have hEvalPos2 := (hroots t).1 ht
    obtain ⟨O, hO, htMem14, y, Φ, hΦ, hw⟩ := key t hEvalPos2
    obtain ⟨hbij, hnorm, hN⟩ := hw t htMem14
    refine ⟨t, hEvalPos2, ?_⟩
    rw [hN, Finset.prod_ne_zero_iff]
    intro i _
    obtain ⟨z, hz, hzEq⟩ := htSpec _ (hbij.mapsTo (mem_univ i))
    have hpos := hFiberSizePos _ (hbij.mapsTo (mem_univ i)).1 z hz hzEq
    rw [← hnorm i] at hpos
    intro h
    rw [h] at hpos
    simp at hpos
  · intro t ht
    simp only [Set.mem_ofPred_eq, HasNonzeroLiftOnFiber] at ht
    push Not at ht
    obtain ⟨x, hx, hxSpec⟩ := ht
    have hpx : C.p x = point2 t := hx.2
    have hEvalPos2 : Q.eval t ≠ 0 := by rw [hQ, ← hpx]; exact hC.2.1 x hx.1
    obtain ⟨O, hO, htMem14, y, Φ, hΦ, hw⟩ := key t hEvalPos2
    obtain ⟨hbij, hnorm, hN⟩ := hw t htMem14
    obtain ⟨i, -, hi⟩ := hbij.surjOn hx
    have hi' : y i t = x := hi
    refine ⟨hEvalPos2, ?_⟩
    rw [hN]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h0 : fiberNormSq π s x = 0 := hFiberSizeZero x hxSpec
    rw [← hi', ← hnorm i] at h0
    exact pow_eq_zero_iff two_ne_zero |>.1 h0

end ArithmeticCore.MilnorWood2.Order
