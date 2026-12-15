/- Reading edition
Shows from the analytic inputs that for fixed dimensions and degree there exist exponents
such that every valid datum with these parameters satisfies the contraction estimate for
its closure.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel
namespace ProjectiveVarieties2.OperatorModel
theorem uniform_contraction_exponents_exist : AnalyticInputs → ∀ N n d : ℕ, ∃ u u' : ℕ,
    forallValidData fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → Cert.IteratedDerivativeGrowthBound J u u' D.ϑ := by
  intro o N n d
  obtain ⟨B, e, hE, hB⟩ := o.ProjectiveCurvatureBounds n N d
  refine ⟨e, 2, ?_⟩
  rintro σ J J' _ _ D hD rfl rfl rfl
  obtain ⟨C, C0, hC⟩ := o.etaPoly σ.n σ.r D.m D.𝒢
  refine ⟨C * B, fun p U G G' P hc G₁ g f₁ hAlgCoord hg y hy j v R ρ hOneLeR hRhoLe hR hρ => ?_⟩
  have hRNonneg : 0 ≤ R := zero_le_one.trans hOneLeR
  rcases hRhoLe.eq_or_lt with rfl | hRhoLe
  · rcases j with _ | j
    · rw [Subsingleton.elim v ![]]
      simp
    · rw [zero_pow (by omega), mul_zero]
      positivity
  have h := fun t ht => hD (G' t) (o.holomorphicCharts _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, IsProjectiveEmbedding σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨X₀, ε₀, -⟩ := o.holomorphicCharts _ _ _ _ 0 0 J U G₁ f₁ y hy
  have ex : ∀ t, ∃ (X : KahlerManifold σ.n) (ε : X.M → SquareMatrix σ.N), t ∈ U → IsProjectiveEmbedding σ.d (G₁ t) X ε := fun t => by
    by_cases ht : t ∈ U
    · exact (o.holomorphicCharts _ _ _ _ 0 0 J U G₁ f₁ t ht).imp fun _ h => h.imp fun _ h _ => h
    · exact ⟨X₀, ε₀, fun h => (ht h).elim⟩
  choose X ε₁ hLocal16 using ex
  choose μ hμ using fun i => (o.cellDecomposition.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj y hy (v i)).1
  choose ν hν using fun i => (o.cellDecomposition.2 _ _ _ _ 0 0 J U G₁ X ε₁ f₁ hLocal16 y hy (v i)).1
  obtain ⟨b, -, ι, fr, -, hIota⟩ := (h y hy).2.1 _ rfl
  obtain ⟨ψ, mp, hValIff⟩ := o.lineFieldFactorization σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) (pj y hy) (G₁ y) (X y) (ε₁ y) (g y) _ (hLocal16 y hy)
    (hg y hy).1 (hg y hy).2 ((h y hy).2.2 (G y) (P y) (hc.patch y hy)).1
  obtain ⟨O, hO, -, Φ, μ', mt, hChart, -⟩ := o.localTrivialization3 σ J J' D hD p U G G' P hc y hy
  have key := hC _ (X y) (D.K (G' y)) ψ _ _ b j μ ν (B * R ^ e / ρ ^ 2) hValIff fr fun i => ⟨o.auxInput11 σ J J' p U G G' P hc G₁ g f₁ hAlgCoord hg
    y hy _ _ (X y) (ε₁ y) ψ (v i) (μ i) (ν i) (pj y hy) (hLocal16 y hy) mp hValIff.1 (hμ i) (hν i), by
      rw [← (o.FormFiber _ _ D.𝒢 _ (D.K (G' y)) _ b fr _ (μ i) ((o.classBound _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨y, hO⟩).2.1 (v i))
        ((o.cellDecomposition.1 _ _ _ J' _ _ _ _ (pj y hy)).2.2 _ (hμ i)).1).2.1 (hChart y hO (v i) _ (hμ i))]
      exact o.boundedGensData _ _ D.𝒢 _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt y hO _ _ b fr (v i),
    hB J (G₁ y) _ (X y) (ε₁ y) (ν i) R ρ (hLocal16 y hy) (hν i) hOneLeR hRhoLe (fun m α => ⟨(hR m α).1, (hR m α).2 i⟩) hρ⟩
  have hNormEq : ∀ β : Fin (D.K (G' y)).subspaceRank → ℂ, normSq2 β = ‖ι (ev β)‖ ^ 2 := fun β => by
    rw [LinearIsometry.norm_map]
    exact (EuclideanSpace.norm_sq_eq (ev β)).symm
  have e0 : iteratedFamilyDerivative D.ϑ G' P y ![] = ι (ev ((D.K (G' y)).wordCoords b [] (D.Ω (G' y) (P y)))) :=
    (hIota (P y) 0 _ (fun i => i.elim0) fun i => i.elim0).trans (by rw [List.ofFn_zero])
  have e1 : iteratedFamilyDerivative D.ϑ G' P y v = _ := hIota (P y) j _ μ hμ
  rw [hNormEq, hNormEq, ← e0, ← e1, ← mul_pow] at key
  have hNormLe := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 key
  rw [← le_div_iff₀ (by positivity)]
  refine hNormLe.trans_eq ?_
  rw [← mul_div_assoc, div_pow, pow_mul, mul_assoc C, div_mul_eq_mul_div]

end ProjectiveVarieties2.OperatorModel
