/- Reading edition
Applies the scalar disk estimate to the metric along a coefficientwise holomorphic family
of forms to bound the squared norm of its derivative.
-/

import P.Hypersurfaces.H.HypersurfaceMetricProofFramework

open Filter Topology Metric
open scoped InnerProductSpace

namespace SmoothHypersurfaces2.OperatorModel

theorem metric_disk_derivative_bound : FoundationalBounds → SchwarzDiskBound → DiskBoundFromMetric := by
  intro sl artinHasseCoeff n d r c θ m Φ η t₀ t R logDetDefect rationalPhase ht hv
  obtain ⟨V, hV⟩ : ∃ V : ℂ → ComplexPolynomial n, ∀ s ξ, HasCoeffDerivAt Φ ξ s → V s = ξ := ⟨fun s => Classical.epsilon (HasCoeffDerivAt Φ · s), fun s ξ h =>
    MvPolynomial.ext _ _ fun α => (Classical.epsilon_spec (p := (HasCoeffDerivAt Φ · s)) ⟨ξ, h⟩ α).unique (h α)⟩
  have g : ∀ s ∈ ball t₀ R, IsAnalyticGerm d Φ s := fun s u => ⟨fun α => (logDetDefect α).analyticAt (isOpen_ball.mem_nhds u),
    mem_of_superset (isOpen_ball.mem_nhds u) fun x v => (rationalPhase x v).1⟩
  have k : ∀ s ∈ ball t₀ R, IsAnalyticGerm d V s ∧ HasCoeffDerivAt Φ (V s) s := fun s u => by
    obtain ⟨ξ, a, b⟩ := ((sl n d).2.2.2 Φ s (g s u)).2.1
    have e : ∀ᶠ x in 𝓝 s, ξ x = V x := b.mono fun x h => (hV x _ h).symm
    refine ⟨⟨fun α => (a.1 α).congr (e.mono fun x h => congrArg (fun F : ComplexPolynomial n => F.coeff α) h), (a.2.and e).mono fun x h => ?_⟩, ?_⟩
    · rw [← h.2]
      exact h.1
    · rw [← e.self_of_nhds]
      exact b.self_of_nhds
  have q : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := fun v => inner_self_eq_norm_sq (𝕜 := ℂ) v
  have q' : ∀ v : EuclideanSpace ℂ (Fin r × Fin r), gramDet (fun _ : Fin 1 => v) = ‖v‖ ^ 2 := fun v => by
    rw [gramDet, Matrix.det_unique]
    exact q v
  rw [← hV t η hv]
  refine artinHasseCoeff (fun s => ‖θ (Φ s) (V s)‖ ^ 2) t₀ R c m.pos (fun s u => ContinuousAt.continuousWithinAt ?_) (fun s u p => ?_) t ht
  · have a := ((sl n d).2.2.2 V s (k s u).1).1
    have := (Complex.continuous_re.tendsto _).comp (m.cont ℂ (𝓝 s) Φ V V _ _ _ (rationalPhase s u).2 ((sl n d).2.2.2 Φ s (g s u)).1 a a)
    simp only [Function.comp_def, q] at this
    exact this
  · have := (m.support 1 Φ (fun _ => V) (V s) s (g s u) (rationalPhase s u).2 (fun _ => (k s u).1) (k s u).2 (p.trans_eq (q' _).symm)).2
      (Submodule.subset_span ⟨0, rfl⟩)
    simp only [q'] at this
    exact this

end SmoothHypersurfaces2.OperatorModel
