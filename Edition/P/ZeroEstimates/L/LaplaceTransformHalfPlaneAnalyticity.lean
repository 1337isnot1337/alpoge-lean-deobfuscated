/- Reading edition
Proves that the Laplace transform ∫0^∞ f(t) e^(-st) dt is analytic on the open half-plane
Re(s) > σ0 whenever t ↦ f(t) e^(-σt) is integrable on (0, ∞) for every σ > σ0.
-/

module

public import P.ZeroEstimates.N.NonnegativeLaplaceAbscissaExtension

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology
open ZeroEstimates.LaplaceTheory

theorem analyticOnNhd_laplaceTransform {f : ℝ → ℂ} {σ₀ : ℝ}
    (hint : ∀ σ : ℝ, σ₀ < σ →
      IntegrableOn (fun t : ℝ => f t * Complex.exp (-(σ : ℂ) * t)) (Set.Ioi 0)) :
    AnalyticOnNhd ℂ (fun s : ℂ => ∫ t in Set.Ioi (0 : ℝ), f t * Complex.exp (-s * t))
      {s : ℂ | σ₀ < s.re} :=
  (differentiableOn_laplace_transform hint).analyticOnNhd (isOpen_right_half_plane2 σ₀)

end ZeroEstimates
