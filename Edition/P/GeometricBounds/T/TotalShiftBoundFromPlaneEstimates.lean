/- Reading edition
Combines continuity of fiber traces, localization of logarithmic singularities and
boundary period estimates with the plane bound to control total shift.
-/

import P.GeometricBounds.O.OrderAndAnalyticReductionAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Order
open Hyperbolic2 (ComplexVec normSq2)

section Lemmas
variable {X Z G : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G] [MulAction G Z]

private lemma exists_local_sections_fiber_sum_eq (hLiftedFacts : CurveLiftedSectionFacts) {C : BranchedDomain X 1} {π : Z → X} (hCurve8 : C.IsFiniteCover)
    (hpr : IsPrincipalCoverOn G π C.Ω) {t : ℂ} (ht : t ∉ discriminantZeros C) : ∃ O ∈ 𝓝 t, ∃ τ : Fin C.indexWeight → ℂ → Z,
      (∀ i, IsLocalSection2 (C.pull π) O (τ i)) ∧ ∀ t' ∈ O, ∀ g : X → ℝ, ∑ᶠ x ∈ C.stableLead (point2 t'), g x = ∑ i, g (π (τ i t')) := by
  obtain ⟨-, hfin, hClosed, -, -⟩ := hLiftedFacts X Z G C π hCurve8 hpr
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hfin.isClosed.isOpen_compl t ht
  obtain ⟨τ, hτ, hbij⟩ := hClosed (ball t ε) isOpen_ball (convex_ball t ε) hball
  refine ⟨ball t ε, ball_mem_nhds t hε, τ, hτ, fun t' ht' g => ?_⟩
  rw [← (hbij t' ht').image_eq, finsum_mem_image (hbij t' ht').injOn, finsum_mem_univ,
    finsum_eq_sum_of_fintype]

private lemma continuous_at_fiber_sum (hLiftedFacts : CurveLiftedSectionFacts) {C : BranchedDomain X 1} {π : Z → X} (hCurve8 : C.IsFiniteCover)
    (hpr : IsPrincipalCoverOn G π C.Ω) {L : X → ℝ} (hL : ContinuousOn L C.Ω) {t : ℂ} (ht : t ∉ discriminantZeros C) :
    ContinuousAt (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), L x) t := by
  obtain ⟨O, hO, τ, hτ, hsum⟩ := exists_local_sections_fiber_sum_eq hLiftedFacts hCurve8 hpr ht
  have hi : ∀ i, ContinuousAt (fun t' => L (π (τ i t'))) t := fun i =>
    (hL.comp (hpr.covering.continuousOn.comp (hτ i).2.1 fun t' ht' => ((hτ i).2.2 t' ht').1)
      fun t' ht' => ((hτ i).2.2 t' ht').1).continuousAt hO
  have hcont : ContinuousAt (fun t' => ∑ i, L (π (τ i t'))) t := tendsto_finsetSum Finset.univ fun i _ => hi i
  exact hcont.congr (eventually_of_mem hO fun t' ht' => (hsum t' ht' L).symm)

end Lemmas

private lemma log_support_subset_discriminant_zeros {X : Type} (C : BranchedDomain X 1) (L : X → ℝ) (δ c : ℝ) (a : ℂ →₀ ℝ)
    (hcont : ∀ t ∉ discriminantZeros C, ContinuousAt (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), L x) t)
    (ha : ∀ s : ComplexVec 1, MvPolynomial.eval s C.Δ ≠ 0 → s 0 ∉ a.support → |∑ᶠ x ∈ C.stableLead s, L x -
      (a.sum fun β r => r * Real.log (‖s 0 - β‖ ^ 2)) - δ * Real.log (1 + normSq2 s)| ≤ c) :
    ↑a.support ⊆ discriminantZeros C := by
  intro β hβ
  by_contra hr
  have hβ' : β ∈ a.support := hβ
  have hCoeffNe : a β ≠ 0 := Finsupp.mem_support_iff.1 hβ'
  have hNormSqModel : ∀ t : ℂ, normSq2 (point2 t) = ‖t‖ ^ 2 := fun t => by simp [normSq2, point2]
  set E := a.support.erase β with hE
  set f : ℂ → ℝ := fun t => ∑ᶠ x ∈ C.stableLead (point2 t), L x -
    ((∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2)) + δ * Real.log (1 + ‖t‖ ^ 2)) with hf
  have hfc : ContinuousAt f β := by
    refine (hcont β hr).sub (ContinuousAt.add ?_ ?_)
    · refine tendsto_finsetSum E fun β' hβ' => ContinuousAt.mul continuousAt_const ?_
      refine ContinuousAt.log (by fun_prop) ?_
      have : β' ≠ β := (Finset.mem_erase.1 hβ').1
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 this.symm))
    · refine continuousAt_const.mul (ContinuousAt.log (by fun_prop) (by positivity))
  have hLogApprox : ∀ t, t ≠ β → t ∉ E → t ∉ discriminantZeros C → |f t - a β * Real.log (‖t - β‖ ^ 2)| ≤ c := by
    intro t htNe htNotE htNotMem2
    have h1 : MvPolynomial.eval (point2 t) C.Δ ≠ 0 := htNotMem2
    have h2 : (point2 t) 0 ∉ a.support := by
      intro h
      exact htNotE (Finset.mem_erase.2 ⟨htNe, h⟩)
    have := ha (point2 t) h1 h2
    have hsum : (a.sum fun β r => r * Real.log (‖(point2 t) 0 - β‖ ^ 2)) =
        a β * Real.log (‖t - β‖ ^ 2) + ∑ β' ∈ E, a β' * Real.log (‖t - β'‖ ^ 2) := by
      rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hβ']
      rfl
    rw [hsum, hNormSqModel] at this
    convert this using 2
    simp only [hf]
    ring
  have hEventuallyClose : ∀ᶠ t in 𝓝[≠] β, |f t - f β| < 1 := by
    have := hfc.eventually (Metric.ball_mem_nhds (f β) one_pos)
    refine nhdsWithin_le_nhds (this.mono fun t ht => ?_)
    simpa [Real.dist_eq] using ht
  have hEventNotE : ∀ᶠ t in 𝓝[≠] β, t ∉ E := by
    have hBetaNotE : β ∉ E := Finset.notMem_erase β a.support
    exact nhdsWithin_le_nhds ((E.finite_toSet.isClosed.isOpen_compl).mem_nhds hBetaNotE)
  have hEventNotBad : ∀ᶠ t in 𝓝[≠] β, t ∉ discriminantZeros C := by
    have hcont' : Continuous fun t : ℂ => MvPolynomial.eval (point2 t) C.Δ :=
      (MvPolynomial.continuous_eval C.Δ).comp (continuous_pi fun _ => continuous_id)
    have : {t : ℂ | MvPolynomial.eval (point2 t) C.Δ ≠ 0} ∈ 𝓝 β :=
      (isOpen_ne_fun hcont' continuous_const).mem_nhds hr
    exact nhdsWithin_le_nhds this
  have hEventNe : ∀ᶠ t in 𝓝[≠] β, t ≠ β := self_mem_nhdsWithin
  set M := (c + |f β| + 1) / |a β| with hM
  have hlim : Tendsto (fun t : ℂ => Real.log (‖t - β‖ ^ 2)) (𝓝[≠] β) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℂ => ‖t - β‖ ^ 2) (𝓝 β) (𝓝 (‖β - β‖ ^ 2)) := by
        exact ((continuous_id.sub continuous_const).norm.pow 2).tendsto β
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [hEventNe] with t ht
      exact pow_pos (norm_pos_iff.2 (sub_ne_zero.2 ht)) 2
  have hLogLt : ∀ᶠ t in 𝓝[≠] β, Real.log (‖t - β‖ ^ 2) < -M := hlim.eventually (eventually_lt_atBot _)
  obtain ⟨t, h1, h2, h3, h4, h5⟩ := (hEventuallyClose.and (hEventNotE.and (hEventNotBad.and (hEventNe.and hLogLt)))).exists
  have hk := hLogApprox t h4 h2 h3
  have hpos : 0 < |a β| := abs_pos.2 hCoeffNe
  have hbound : |a β| * |Real.log (‖t - β‖ ^ 2)| ≤ c + |f β| + 1 := by
    rw [← abs_mul]
    have e1 : |a β * Real.log (‖t - β‖ ^ 2)| ≤ |f t - a β * Real.log (‖t - β‖ ^ 2)| + |f t| := by
      have := abs_sub (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))
      simp only [sub_sub_cancel] at this
      linarith [abs_sub_comm (f t) (f t - a β * Real.log (‖t - β‖ ^ 2))]
    have e2 : |f t| ≤ |f β| + 1 := by
      have := abs_sub_abs_le_abs_sub (f t) (f β)
      linarith
    linarith
  have hlt : M < |Real.log (‖t - β‖ ^ 2)| := by
    rw [abs_of_neg (by
      have : 0 ≤ M := div_nonneg (by linarith [abs_nonneg (f β), show 0 ≤ c from (abs_nonneg _).trans hk]) hpos.le
      linarith)]
    linarith
  have : c + |f β| + 1 < |a β| * |Real.log (‖t - β‖ ^ 2)| := by
    have := mul_lt_mul_of_pos_left hlt hpos
    rwa [hM, mul_div_cancel₀ _ hpos.ne'] at this
  linarith

private lemma exists_log_fiber_norm_sq_upper_bound {X Z G T : Type} [TopologicalSpace X] [TopologicalSpace Z] [Group G]
    [MulAction G Z] [MulAction G T] {C : BranchedDomain X 1} {π : Z → X} {c : T → T → ℝ} {s : Z → ℂ} {L : X → ℝ}
    (hd : IsPositivitySetup G C π c s L) : ∃ K, 0 ≤ K ∧ ∀ x ∈ C.Ω, Real.log (fiberNormSq π s x) ≤ L x + K := by
  obtain ⟨-, C₀, hC₀⟩ := hd.hDense12
  refine ⟨max (Real.log C₀) 0, le_max_right _ _, fun x hx => ?_⟩
  have hsum : ∀ u : Finset (π ⁻¹' {x}), ∑ z ∈ u, ‖s z‖ ^ 2 ≤ C₀ * Real.exp (L x) := by
    intro u
    have hSumMap : ∑ z ∈ u, ‖s z‖ ^ 2 = ∑ z ∈ u.map (Function.Embedding.subtype _), ‖s z‖ ^ 2 := by
      rw [Finset.sum_map]; rfl
    rw [hSumMap]
    refine hC₀ x hx _ fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hz
    exact y.2
  have hnn : 0 ≤ fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := fun z => by positivity
  have hSummable : Summable fun z : π ⁻¹' {x} => ‖s z‖ ^ 2 := summable_of_sum_le hnn hsum
  have hle : fiberNormSq π s x ≤ C₀ * Real.exp (L x) := hSummable.tsum_le_of_sum_le hsum
  obtain ⟨z, hz, hzSpec⟩ := hd.alive (C.p x) x ⟨hx, rfl⟩
  have hpos : 0 < fiberNormSq π s x :=
    lt_of_lt_of_le (by positivity) (hSummable.le_tsum ⟨z, hz⟩ fun j _ => hnn j)
  have hC : 0 < C₀ := pos_of_mul_pos_left (hpos.trans_le hle) (Real.exp_pos _).le
  calc Real.log (fiberNormSq π s x) ≤ Real.log (C₀ * Real.exp (L x)) := Real.log_le_log hpos hle
    _ = Real.log C₀ + L x := by rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    _ ≤ L x + max (Real.log C₀) 0 := by linarith [le_max_left (Real.log C₀) 0]

theorem total_shift_from_plane_bound : TotalShiftFromPlaneBound := by
  intro _ hLiftedFacts hgauge hconn htrace hPeriodic hSizeBound X Z G T _ _ _ _ _ _ C π c s L δ k β e σ r₀ m hd hHomog hEndpoint
    hMeasure
  obtain ⟨t₀⟩ : Nonempty T := inferInstance
  obtain ⟨u, hu⟩ := hgauge X Z G T C π c s L t₀ hd
  obtain ⟨μ, a, ha⟩ := hconn X Z G T C π c s L t₀ u hd hu
  obtain ⟨-, -, hμ, hW, hA, hTrace⟩ :=
    htrace X Z G T C π c (fun x => Real.log (fiberNormSq π s x)) μ a u hd.patchState hd.principal ha
  obtain ⟨-, hfin, -⟩ := hLiftedFacts X Z G C π hd.patchState hd.principal
  set S := hfin.toFinset with hS
  have hSc : ((↑S : Set ℂ)ᶜ) = (discriminantZeros C)ᶜ := by simp [hS]
  have hMemS : ∀ t, t ∈ S ↔ t ∈ discriminantZeros C := fun t => hfin.mem_toFinset
  obtain ⟨b, c₀, hb⟩ := hHomog
  have hsupp := log_support_subset_discriminant_zeros C L δ c₀ b
    (fun t ht => continuous_at_fiber_sum hLiftedFacts hd.patchState hd.principal hd.cont ht) hb
  obtain ⟨K, hK0, hK⟩ := exists_log_fiber_norm_sq_upper_bound hd
  have hSum : HasSubharmonicLogGrowth S (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), Real.log (fiberNormSq π s x)) δ := by
    refine ⟨hSc ▸ hW, fun t ht => ?_, b, c₀ + C.indexWeight * K, fun t ht => ?_⟩
    · rw [(hTrace t ((hMemS t).not.1 ht)).1]
      exact finsum_nonneg fun x => finsum_nonneg fun hx => hμ x hx.1
    · have htNotMem2 : t ∉ discriminantZeros C := (hMemS t).not.1 ht
      obtain ⟨O, hO, τ, hτ, hsum⟩ := exists_local_sections_fiber_sum_eq hLiftedFacts hd.patchState hd.principal htNotMem2
      have hTMem2 := mem_of_mem_nhds hO
      have h1 := hb (point2 t) htNotMem2 fun h => htNotMem2 (hsupp h)
      have hNormSqModel : normSq2 (point2 t) = ‖t‖ ^ 2 := by simp [normSq2, point2]
      have hbs : (b.sum fun β r => r * Real.log (‖(point2 t) 0 - β‖ ^ 2)) =
          ∑ β ∈ S, b β * Real.log (‖t - β‖ ^ 2) :=
        Finsupp.sum_of_support_subset b (fun x hx => (hMemS x).2 (hsupp hx)) _ fun _ _ => by simp
      rw [hbs, hNormSqModel] at h1
      have h2 : ∑ᶠ x ∈ C.stableLead (point2 t), Real.log (fiberNormSq π s x) ≤ ∑ᶠ x ∈ C.stableLead (point2 t), L x + C.indexWeight * K := by
        rw [hsum t hTMem2, hsum t hTMem2]
        calc ∑ i, Real.log (fiberNormSq π s (π (τ i t))) ≤ ∑ i, (L (π (τ i t)) + K) :=
              Finset.sum_le_sum fun i _ => hK _ ((hτ i).2.2 t hTMem2).1
          _ = ∑ i, L (π (τ i t)) + C.indexWeight * K := by simp [Finset.sum_add_distrib]
      linarith [(abs_le.1 h1).2]
  have hBetaMem : ∀ i, β i ∈ S.insertNone := by
    intro i
    cases hi : β i with
    | none => exact Finset.none_mem_insertNone
    | some b' => exact Finset.some_mem_insertNone.2 ((hMemS b').2 ((hEndpoint.2.2.1 i).2.1 b' hi))
  have key := hSizeBound S (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), Real.log (fiberNormSq π s x))
    (fun t => ∑ᶠ x ∈ C.stableLead (point2 t), a x) (fun b' => ∑ i with β i = b', m i) δ C.indexWeight hSum (hSc ▸ hA)
    (fun t ht => by rw [(hTrace t ((hMemS t).not.1 ht)).1]; exact (hTrace t ((hMemS t).not.1 ht)).2) fun b' hb' =>
      hPeriodic X Z G T C π c _ μ a u k β e σ r₀ m b' hd.patchState hd.principal ha hEndpoint hMeasure fun c' hc' => by
        subst hc'
        exact (hMemS c').1 (Finset.some_mem_insertNone.1 hb')
  rwa [Finset.sum_fiberwise_of_maps_to fun i _ => hBetaMem i] at key

end ArithmeticCore.MilnorWood2.Order
