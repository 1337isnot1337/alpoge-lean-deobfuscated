/- Reading edition
Shows that finitely many nonzero projective points over a finitely generated
characteristic-zero field are covered by affine charts that are smooth with fraction field
the whole field, using weighted state constructions.
-/

import P.Varieties.A.AnalyticAbcAssemblyChain
import P.Varieties.F.FractionRingOfAffineCharts
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties2

theorem smooth_chart_cover_exists : ExplicitEstimateStatements → SmoothChartCoverExists := by
  intro z N r E L _ _ _ _ x fg hx
  obtain ⟨M, w, hwSpec, wn, hwBound, h⟩ := AffineChartFractionRings.exists_projective_generators_adjoin_ratios x fg hx
  obtain ⟨n, τ, tb⟩ := AffineChartFractionRings.exists_isTranscendenceBasis2 fg
  obtain ⟨Y, H⟩ := z.smoothModelMonomial E L ⟨M, w, hwSpec, wn, hwBound⟩ n 1 1 (fun _ => X 0) ⟨τ, tb⟩ (fun _ => isHomogeneous_X _ _) ⟨0, (aeval_X w 0).trans_ne (wn 0)⟩
  refine ⟨Y.M, Y.x, fun b => ⟨Y.x_ne b, AffineChartFractionRings.chart2 Y.coordinatesGenerateField Y.x_zero (Y.x_ne b), (H b).1, fun i => ?_⟩⟩
  obtain ⟨b₀, le, -⟩ := (H b).2
  obtain ⟨l, n, m⟩ := h b₀ i
  exact ⟨l, n, fun j => le (m j)⟩

end ProjectiveVarieties2
