/- Reading edition
Combines connectedness and the identity principle on a punctured complex disk with
polynomial analyticity to realize any finitely generated rational subalgebra of a
meromorphic germ field by holomorphic evaluations on a punctured disk.
-/

import P.GeometricBounds.L.LaurentSeriesScalarIdentities
import P.GeometricBounds.L.LocalModelGrowthWiring

noncomputable section

namespace ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth

open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open LaurentFiltrations (CellDecomposition)
open RootMonodromy (monicPolynomialRootFacts puiseuxRootParametrization)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace fg_subalgebra_analytic_eval

theorem isPreconnected_punctured_ball (r : ℝ) : IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have h : ball (0 : ℂ) r \ {0} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hZNonneg3⟩
      exact ⟨(‖z‖, z.arg), ⟨⟨norm_pos_iff.2 hZNonneg3, mem_ball_zero_iff.1 hz⟩, trivial⟩,
        Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨⟨htMem, hTraceHeight⟩, -⟩, rfl⟩
      show (t : ℂ) * Complex.exp (θ * Complex.I) ∈ ball (0 : ℂ) r \ {0}
      refine ⟨?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos htMem, mul_one]
        exact hTraceHeight
      · simp only [mem_singleton_iff, mul_eq_zero, Complex.ofReal_eq_zero, Complex.exp_ne_zero,
          or_false]
        exact htMem.ne'
  rw [h]
  refine (isPreconnected_Ioo.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  exact (Complex.continuous_ofReal.comp continuous_fst).mul (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const))

theorem analytic_eq_zero_on_punctured_ball {F : ℂ → ℂ} {r : ℝ} (hF : AnalyticOnNhd ℂ F (ball 0 r \ {0}))
    (h0 : F =ᶠ[𝓝[≠] 0] 0) : EqOn F 0 (ball 0 r \ {0}) := by
  rcases le_or_gt r 0 with hr | hr
  · intro z hz
    exact absurd (mem_ball_zero_iff.1 hz.1) (by linarith [norm_nonneg z])
  obtain ⟨δ, hδ, hsub⟩ :=
    Metric.mem_nhdsWithin_iff.1 (show {x | F x = (0 : ℂ → ℂ) x} ∈ 𝓝[≠] (0 : ℂ) from h0)
  have hz₀ : ∀ ρ : ℝ, 0 < ρ → ((ρ / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) ρ \ {0} := by
    intro ρ h
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos h)]
      linarith
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (half_pos h).ne'
  have hm := hz₀ _ (lt_min hδ hr)
  refine hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isPreconnected_punctured_ball r)
    ⟨ball_subset_ball (min_le_right δ r) hm.1, hm.2⟩ ?_
  refine Filter.eventually_of_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hm) ?_
  intro z hz
  exact hsub ⟨ball_subset_ball (min_le_left δ r) hz.1, hz.2⟩

theorem differentiableOn_update_zero2 {F g : ℂ → ℂ} {r : ℝ}
    (hF : DifferentiableOn ℂ F (ball 0 r \ {0})) (hg : AnalyticAt ℂ g 0)
    (hFg : F =ᶠ[𝓝[≠] 0] g) : DifferentiableOn ℂ (Function.update F 0 (g 0)) (ball 0 r) := by
  intro z hz
  by_cases hZNonneg3 : z = 0
  · subst hZNonneg3
    refine (hg.differentiableAt.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_nhdsWithin_iff.1 hFg] with x hx
    by_cases hx0 : x = 0
    · subst hx0
      simp
    · rw [Function.update_of_ne hx0]
      exact hx hx0
  · have hU : ball (0 : ℂ) r \ {0} ∈ 𝓝 z :=
      (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hz, hZNonneg3⟩
    have hd : DifferentiableAt ℂ F z := (hF z ⟨hz, hZNonneg3⟩).differentiableAt hU
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [eventually_ne_nhds hZNonneg3] with x hx
    rw [Function.update_of_ne hx]

theorem analyticAt_mvPolynomial_eval5 {n : ℕ} (f : Fin n → ℂ → ℂ) (z : ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) z)
    (p : MvPolynomial (Fin n) ℚ) :
    AnalyticAt ℂ (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f p) z := by
  refine MvPolynomial.induction_on (motive := fun p =>
    AnalyticAt ℂ (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f p) z) p
    (fun a => ?_) (fun p q hp hq => ?_) (fun p i hp => ?_)
  · rw [MvPolynomial.eval₂Hom_C]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ => algebraMap ℚ ℂ a) z)
  · rw [map_add]
    exact hp.add hq
  · rw [map_mul, MvPolynomial.eval₂Hom_X']
    exact hp.mul (hf i)

theorem embed_mvPolynomial_eq_eval {n : ℕ} {K : Type} [Field K] (ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ)
    (ψ : MvPolynomial (Fin n) ℚ →+* K) (f : Fin n → ℂ → ℂ)
    (hf : ∀ i, ι (ψ (MvPolynomial.X i)) = f i) (p : MvPolynomial (Fin n) ℚ) :
    ι (ψ p) = (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f p : ℂ → ℂ) := by
  have h : ι.comp ψ =
      (Germ.coeRingHom _).comp (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f) := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · exact RingHom.congr_fun (RingHom.ext_rat ((ι.comp ψ).comp MvPolynomial.C)
        (((Germ.coeRingHom _).comp
          (MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f)).comp MvPolynomial.C)) a
    · rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', hf i]
      rfl
  exact RingHom.congr_fun h p

end fg_subalgebra_analytic_eval

theorem fg_subalgebra_analytic_eval : FiniteTypeHolomorphicRealization := by
  classical
  intro G S hS
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    ((Subalgebra.fg_iff_finiteType S).1 hS)
  have hrep : ∀ x : G.K, ∃ f : ℂ → ℂ, G.ι x = f := fun x =>
    Filter.Germ.inductionOn (G.ι x) (p := fun g => ∃ f : ℂ → ℂ, g = f) (fun f => ⟨f, rfl⟩)
  choose f hf using fun i : Fin n => hrep (φ (MvPolynomial.X i) : G.K)
  have hEventAnalytic : ∀ i, ∀ᶠ z in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ (f i) z := fun i =>
    ((G.range (f i)).1 ⟨_, hf i⟩).eventually_analyticAt
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1
    (show {z | ∀ i, AnalyticAt ℂ (f i) z} ∈ 𝓝[≠] (0 : ℂ) from Filter.eventually_all.2 hEventAnalytic)
  set Ψ := MvPolynomial.eval₂Hom (algebraMap ℚ (ℂ → ℂ)) f with hΨ
  have hPsiAnalytic3 : ∀ p, AnalyticOnNhd ℂ (Ψ p) (ball 0 r \ {0}) := fun p z hz =>
    fg_subalgebra_analytic_eval.analyticAt_mvPolynomial_eval5 f z (hsub ⟨hz.1, hz.2⟩) p
  have hIotaPhi : ∀ p, G.ι (φ p : G.K) = (Ψ p : ℂ → ℂ) := fun p =>
    fg_subalgebra_analytic_eval.embed_mvPolynomial_eq_eval G.ι (S.val.comp φ).toRingHom f hf p
  have hHalfMem : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r \ {0} := by
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      linarith
    · simp only [mem_singleton_iff, Complex.ofReal_eq_zero]
      exact (half_pos hr).ne'
  let pt : ℂ → ℂ := fun s => if s ∈ ball (0 : ℂ) r \ {0} then s else ((r / 2 : ℝ) : ℂ)
  have hPtMem : ∀ s, pt s ∈ ball (0 : ℂ) r \ {0} := by
    intro s
    by_cases hs : s ∈ ball (0 : ℂ) r \ {0}
    · simp only [pt, hs, ↓reduceIte]
    · simp only [pt, hs, ↓reduceIte]
      exact hHalfMem
  have hPtEq : ∀ s ∈ ball (0 : ℂ) r \ {0}, pt s = s := fun s hs => by
    simp only [pt, hs, ↓reduceIte]
  have hKerLe : ∀ s, RingHom.ker φ.toRingHom ≤
      RingHom.ker ((Pi.evalRingHom (fun _ : ℂ => ℂ) (pt s)).comp Ψ) := by
    intro s p hp
    rw [RingHom.mem_ker] at hp ⊢
    have hp0 : (φ p : G.K) = 0 := by
      rw [show φ p = 0 from hp]
      rfl
    have hc : ((Ψ p : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((0 : ℂ → ℂ) : Germ _ ℂ) := by
      rw [← hIotaPhi p, hp0, map_zero]
      rfl
    exact fg_subalgebra_analytic_eval.analytic_eq_zero_on_punctured_ball (hPsiAnalytic3 p) (Germ.coe_eq.1 hc) (hPtMem s)
  let e : ℂ → S →+* ℂ := fun s => (φ.toRingHom.liftOfSurjective hφ) ⟨_, hKerLe s⟩
  have he : ∀ s p, e s (φ p) = Ψ p (pt s) := fun s p =>
    RingHom.liftOfSurjective_comp_apply φ.toRingHom hφ ⟨_, hKerLe s⟩ p
  refine ⟨r, hr, e, fun a => ?_⟩
  obtain ⟨p, rfl⟩ := hφ a
  have heq : EqOn (fun s => e s (φ p)) (Ψ p) (ball 0 r \ {0}) := by
    intro s hs
    show e s (φ p) = Ψ p s
    rw [he, hPtEq s hs]
  have hdiff : DifferentiableOn ℂ (fun s => e s (φ p)) (ball 0 r \ {0}) :=
    (hPsiAnalytic3 p).differentiableOn.congr heq
  have hg : G.ι (φ p : G.K) = ((fun s => e s (φ p) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    rw [hIotaPhi p]
    exact Germ.coe_eq.2 (Filter.eventuallyEq_of_mem
      (sdiff_mem_nhdsWithin_compl (ball_mem_nhds 0 hr) {0}) heq.symm)
  refine ⟨hdiff, hg, fun h => ?_⟩
  obtain ⟨g, hgMem, hga⟩ := (G.mem _).1 h
  rw [G.value ⟨_, h⟩ g hgMem hga]
  exact fg_subalgebra_analytic_eval.differentiableOn_update_zero2 hdiff hgMem (Germ.coe_eq.1 (hg.symm.trans hga))

end ArithmeticCore.MilnorWood2.Genus2.LocalModelGrowth
