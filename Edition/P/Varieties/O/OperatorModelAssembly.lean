/- Reading edition
Combines the reduction chain with trace orthogonality, projection bounds and matrix
subspace size properties to establish the operator model statement, whose meaning depends
on imported definitions.
-/

import P.Varieties.R.ReductionChainAssembly
import P.Varieties.L.LogChartDerivativeInvariance
set_option autoImplicit false

open MvPolynomial SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel

theorem derivative_norm_invariance_valid (o : ProjectiveGeometryInputs) : forallValidData fun _ J _ _ _ D => DerivativeNormInvariance J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ hCompat y hy j v
  have h := fun t ht => hD (G' t) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.cellDecomposition.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.holomorphic _).1 ((D.Z (G' y)).holomorphic x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.ConeTangentCriterion _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).periodPoints2 ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).periodPoints2 ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).holomorphic x) ha hβ').trans
      (hCompat y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.ConeTangentCriterion _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).holomorphic x) ha hβ).symm
    rwa [chartDensity, chartDensity, ((o.D1 _ _).2.1 x).1, selectionLocal.complexMatrix_id, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [iteratedFamilyDerivative, iteratedFamilyDerivative, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end ProjectiveVarieties2.OperatorModel

namespace ProjectiveVarieties2
open OperatorModel

theorem hVSpec3 : UniformLogChartBounds := by
  have R := reduction_chain_holds
  have o := projective_geometry_inputs_hold
  have hTrace := R.chartTransform2 o
  have hGram := R.lineField o hTrace
  have hDerivFourth := R.localTrivialization3 o (R.operatorData o R.AnalyticityHypothesis) (R.TraceNonvanishingFamily o R.AnalyticityHypothesis)
  have hAux := R.auxInput11 o R.AnalyticityHypothesis
  have q : AnalyticInputs := ⟨o, R.AnalyticityHypothesis, hTrace, hGram, hDerivFourth, R.derivativeRepr o hDerivFourth, R.normSquaredIntegral o, R.chartVolume o R.AnalyticityHypothesis, R.lineFieldFactorization o hTrace hGram, R.TangentProjectionCompatibility o hAux (R.PushedWitnessConstruction o hAux)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.contractBounds q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.ThetaMatrices o hTrace hGram σ J J'
  obtain ⟨κ, hκ⟩ := lattice_theta_bounded (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.holomorphicProps q σ J J' D hD
  have b := R.secondOrderProps q σ J J' D hD
  have e := R.constProps q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.nuProps q σ J J' D hD,
    R.approxValid q σ J J' D hD⟩, derivative_norm_invariance_valid o σ J J' D hD⟩

end ProjectiveVarieties2
