/- Reading edition
Represents invariant function values on fibers by finitely many local analytic sections
and by finitely many lifts along upper half-plane maps.
-/

import P.MixedShimura.L.LiftGrowthAndSubharmonicConstancy
import P.MixedShimura.A.AlgebraicityOfMultivaluedGrowthFunctions

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.AnalyticUniformization.P
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization

theorem embed2 : UniformizationReduction := fun hUniformization d _ h f h0 hf hg =>
  exists_polynomial_clearing h f (hUniformization d h h0) hf fun a ha => hg a ha.1 ha.2.1 ha.2.2

theorem lift_condition_of_analytic_inputs : FiniteLiftFamilyFromInputs := by
  intro hAnalyticInput hBetaInput G d e _ _ h S Γ hS f hf hPowNeZero
  have hI : I ∈ upperHalf := by simp [upperHalf]
  have ho : IsOpen upperHalf := isOpen_lt continuous_const continuous_im
  obtain ⟨r, hr, 𝓑, b1, b2, hCoverEq2⟩ := hS.loc (f I) (hPowNeZero I hI)
  have := fun σ (hσ : σ ∈ 𝓑) => hBetaInput G d e h S Γ hS f hf hPowNeZero I hI _ ((b2 σ hσ).2 _ (mem_ball_self hr))
  choose! B hBOne hMonoParams hInitialBound3 using this
  refine ⟨B '' 𝓑, b1.image _, ?_, fun u hu q hq => ?_⟩
  · rintro _ ⟨σ, hσ, rfl⟩
    exact ⟨hBOne σ hσ, hInitialBound3 σ hσ⟩
  obtain ⟨β, c1, c2, hBetaSpec⟩ := hBetaInput G d e h S Γ hS f hf hPowNeZero u hu q hq
  obtain ⟨γ, hγ, σ, hσ, e1⟩ := hCoverEq2 _ (hBetaSpec I hI) (mem_ball_self hr)
  refine ⟨γ, hγ, B σ, ⟨σ, hσ, rfl⟩, ?_⟩
  have hAnalyticComp : AnalyticOnNhd ℂ (fun t => actFiber γ (B σ t)) upperHalf := fun t ht =>
    (AnalyticAt.comp (g := act5 γ) (f := fun t => (B σ t).1)
      ((hAnalyticInput G _).2 γ ((hS.mem _ (hInitialBound3 σ hσ t ht)).2 γ hγ)).1
      (analyticAt_fst.comp (hBOne σ hσ t ht))).prod (analyticAt_snd.comp (hBOne σ hσ t ht))
  have e2 : β I = actFiber γ (B σ I) := by rw [hMonoParams σ hσ]; exact e1
  obtain ⟨W, hW, hi⟩ := hS.inj _ (hBetaSpec I hI)
  have t1 : ∀ᶠ t in 𝓝 I, (f t, β t) ∈ W := ((hf I hI).prod (c1 I hI)).continuousAt.eventually hW
  have t2 : ∀ᶠ t in 𝓝 I, (f t, actFiber γ (B σ t)) ∈ W :=
    ((hf I hI).prod (hAnalyticComp I hI)).continuousAt.eventually (by rw [e2] at hW; exact hW)
  rw [← c2]
  refine c1.eqOn_of_preconnected_of_eventuallyEq hAnalyticComp (convex_halfSpace_im_gt 0).isPreconnected hI ?_ hu
  filter_upwards [t1, t2, ho.mem_nhds hI] with t a1 a2 a3
  exact congrArg Prod.snd (hi ⟨hBetaSpec t a3, a1⟩ ⟨hS.exists_stabilize_of_monotone γ hγ _ (hInitialBound3 σ hσ t a3), a2⟩ rfl)

section
variable {G : ℕ} {d e R : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (ParameterFiberPair G d e)}
  {Γ : Subgroup (SubFamily G)}

def extensionCandidates (S : Set (ParameterFiberPair G d e)) (F : ParameterFiberPair G d e → R) (w : d → ℂ) : Set R := {v | ∃ q, (w, q) ∈ S ∧ F (w, q) = v}

theorem exists_finite_local_fiber_sections (hS : IsEquivariantSheetCover h S Γ) {F : ParameterFiberPair G d e → R} (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, actFiber γ p.2) = F p)
    {w : d → ℂ} (hw : MvPolynomial.eval w h ≠ 0) : ∃ r > 0, ∃ 𝓑 : Set ((d → ℂ) → StepFiber G e), 𝓑.Finite ∧
      (∀ σ ∈ 𝓑, AnalyticOnNhd ℂ σ (ball w r) ∧ ∀ x ∈ ball w r, (x, σ x) ∈ S) ∧
      ∀ x ∈ ball w r, extensionCandidates S F x = (fun φ => φ x) '' ((fun σ y => F (y, σ y)) '' 𝓑) := by
  obtain ⟨r, hr, 𝓑, b1, b2, hCoverEq2⟩ := hS.loc w hw
  refine ⟨r, hr, 𝓑, b1, b2, fun x hx => Set.ext fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, σ, hσ, e1⟩ := hCoverEq2 _ hq hx
    have e2 : q = actFiber γ (σ x) := e1
    refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [e2]
    exact (hF γ hγ _ ((b2 σ hσ).2 x hx)).symm
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨σ x, (b2 σ hσ).2 x hx, rfl⟩

theorem exists_finite_lifts_covering_values (fl : FiniteLiftFamily) (hS : IsEquivariantSheetCover h S Γ) {F : ParameterFiberPair G d e → R}
    (hF : ∀ γ ∈ Γ, ∀ p ∈ S, F (p.1, actFiber γ p.2) = F p) {a : ℂ → d → ℂ} (ha : ShiftChainCondition h a) :
    ∃ 𝓑 : Set (ℂ → ParameterFiberPair G d e), 𝓑.Finite ∧ (∀ β ∈ 𝓑, Lift h S β) ∧
      ∀ u : ℂ, 0 < u.im → ∀ v ∈ extensionCandidates S F (a u), ∃ β ∈ 𝓑, F (β u) = v := by
  obtain ⟨𝓑, b1, b2, hCoverEq2⟩ := fl G d e h S Γ hS a ha.1 ha.2.1
  refine ⟨(fun β u => (a u, β u)) '' 𝓑, b1.image _, ?_, ?_⟩
  · rintro _ ⟨β, hβ, rfl⟩
    exact ⟨fun u hu => (ha.1 u hu).prod ((b2 β hβ).1 u hu), (b2 β hβ).2, ha.2.2⟩
  · rintro u hu _ ⟨q, hq, rfl⟩
    obtain ⟨γ, hγ, β, hβ, rfl⟩ := hCoverEq2 u hu q hq
    exact ⟨_, ⟨β, hβ, rfl⟩, (hF γ hγ _ ((b2 β hβ).2 u hu)).symm⟩
end

theorem polynomial_relation_of_finite_lifts : InvariantDescentFromInputs := by
  intro _ hUniformization fl _ G d e _ _ h S Γ hS F hA hF hE
  obtain ⟨P, P0, hP⟩ := multivalued_algebraic_of_growth h (extensionCandidates S F) (hUniformization d h hS.ne) (fun w hw => by
    obtain ⟨r, hr, 𝓑, b1, b2, hCoverEq2⟩ := exists_finite_local_fiber_sections hS hF hw
    refine ⟨r, hr, _, b1.image _, ?_, hCoverEq2⟩
    rintro _ ⟨σ, hσ, rfl⟩ x hx
    exact AnalyticAt.comp (g := F) (f := fun y => (y, σ y)) (hA _ ((b2 σ hσ).2 x hx))
      (analyticAt_id.prod ((b2 σ hσ).1 x hx))) fun a ha => by
    obtain ⟨𝓑, b1, b2, hCoverEq2⟩ := exists_finite_lifts_covering_values fl hS hF ha
    choose! C hC using fun β (hβ : β ∈ 𝓑) => hE β (b2 β hβ)
    obtain ⟨M, hM⟩ := (b1.image C).bddAbove
    refine ⟨|M|, fun u u1 hLeMul3 v hWitness => ?_⟩
    obtain ⟨β, hβ, rfl⟩ := hCoverEq2 u (by linarith) v hWitness
    have := (hM ⟨β, hβ, rfl⟩).trans (le_abs_self M)
    exact (hC β hβ u u1 hLeMul3).trans (mul_le_mul this (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_right this (by linarith))) (Real.exp_pos _).le (abs_nonneg M))
  exact ⟨P, P0, fun p hp => hP p.1 (hS.mem p hp).1 _ ⟨p.2, hp, rfl⟩⟩

theorem connected_lift_consequence : SubharmonicConstancyFromInputs := by
  intro hChartInput hModelInput hKAddTwo fl G d e _ _ h S Γ hS hc φ hA hF hL hE p₀ hp₀
  have hw := (hS.mem p₀ hp₀).1
  obtain ⟨c, hConstSpec⟩ := constant_value_of_sublinear_growth laplacian2 hKAddTwo h (extensionCandidates S φ) (fun w hw => by
    obtain ⟨r, hr, 𝓑, b1, b2, hCoverEq2⟩ := exists_finite_local_fiber_sections hS hF hw
    refine ⟨r, hr, _, b1.image _, ?_, ?_, hCoverEq2⟩
    · obtain ⟨q, hq⟩ := hChartInput G d e h S Γ hS ⟨p₀, hp₀⟩ w hw
      have : φ (w, q) ∈ extensionCandidates S φ w := ⟨q, hq, rfl⟩
      rw [hCoverEq2 w (mem_ball_self hr)] at this
      exact Set.Nonempty.of_image ⟨_, this⟩
    · rintro _ ⟨σ, hσ, rfl⟩ x z t ht
      have l1 : AnalyticAt ℂ (fun s : ℂ => x + s • z) t :=
        analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      have hAnalyticGraph : AnalyticAt ℂ (fun s : ℂ => (x + s • z, σ (x + s • z))) t :=
        l1.prod (AnalyticAt.comp (g := σ) (f := fun s : ℂ => x + s • z) ((b2 σ hσ).1 _ ht) l1)
      exact ⟨AnalyticAt.comp (g := φ) (f := fun s : ℂ => (x + s • z, σ (x + s • z)))
        (hA _ ((b2 σ hσ).2 _ ht)) (hAnalyticGraph.restrictScalars (𝕜 := ℝ)), hL _ t hAnalyticGraph
        ((l1.continuousAt.eventually (isOpen_ball.mem_nhds ht)).mono fun s hs => (b2 σ hσ).2 _ hs)⟩)
    (fun a ha ε hε => by
      obtain ⟨𝓑, b1, b2, hCoverEq2⟩ := exists_finite_lifts_covering_values fl hS hF ha
      choose! Y hY using fun β (hβ : β ∈ 𝓑) => hE β (b2 β hβ) ε hε
      obtain ⟨M, hM⟩ := (b1.image Y).bddAbove
      refine ⟨max M 1, fun u u1 hLeMul3 v hWitness => ?_⟩
      obtain ⟨β, hβ, rfl⟩ := hCoverEq2 u (lt_of_lt_of_le one_pos ((le_max_right _ _).trans hLeMul3)) v hWitness
      exact hY β hβ u u1 ((hM ⟨β, hβ, rfl⟩).trans ((le_max_left _ _).trans hLeMul3))) _ hw
  obtain ⟨r, hr, 𝓑, b1, b2, hCoverEq2⟩ := exists_finite_local_fiber_sections hS hF hw
  have ex : ∃ σ ∈ 𝓑, ∃ x ∈ ball p₀.1 r, ∀ᶠ y in 𝓝 x, φ (y, σ y) = c := by
    by_contra hn
    have hUo : IsOpen {w | MvPolynomial.eval w h ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const
    obtain ⟨y, a1, a2, a3⟩ := ((frequently_forall_finset isOpen_ball b1.toFinset (fun σ y => φ (y, σ y) ≠ c) (fun σ hσ x hx => by
      have hσ' := b1.mem_toFinset.1 hσ
      refine ⟨fun k => ContinuousAt.eventually_ne (ContinuousAt.comp (g := φ) (f := fun y => (y, σ y))
        (hA _ ((b2 σ hσ').2 x hx)).continuousAt
        (continuousAt_id.prodMk ((b2 σ hσ').1 x hx).continuousAt)) k, fun k => hn ⟨σ, hσ', x, hx, ?_⟩⟩
      simpa using k) _ (mem_ball_self hr)).and_eventually
        (Filter.Eventually.and (ball_mem_nhds _ hr) (hUo.mem_nhds hw))).exists
    have := hConstSpec y a3
    rw [hCoverEq2 y a2] at this
    obtain ⟨_, ⟨σ, hσ, rfl⟩, k⟩ := this
    exact a1 σ (b1.mem_toFinset.2 hσ) k
  obtain ⟨σ, hσ, x, hx, ev⟩ := ex
  have all := hModelInput G d e h S Γ hS hc (fun p => ((φ p - c : ℝ) : ℂ))
    (fun p hp => AnalyticAt.comp (g := ofRealCLM) (f := fun p => φ p - c) (ofRealCLM.analyticAt _)
      ((hA p hp).sub analyticAt_const))
    ⟨x, σ, ((b2 σ hσ).1 x hx).continuousAt, by
      filter_upwards [ev, isOpen_ball.mem_nhds hx] with y a1 a2
      exact ⟨(b2 σ hσ).2 y a2, by rw [a1, sub_self, ofReal_zero]⟩⟩
  intro q hq
  have e1 := ofReal_eq_zero.1 (all p₀ hp₀)
  have e2 := ofReal_eq_zero.1 (all q hq)
  linarith

end MixedShimura2.AnalyticUniformization.P
