/- Reading edition
Derives a downstream statement from a bundle of auxiliary transcendence inputs, using a
distinguished point evaluation and parameter data extracted from the hypotheses.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.L.LatticeThetaFromLocalExactness

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel

theorem consequence_of_auxiliary_inputs : CoverAndFamilyInputs → thetaSatisfiesTargetProperty := by
  rintro o n N d a J _ θ ha ⟨m, 𝒢, Z, Y', ε, Γ, π, Ω, K, hθ⟩ k U G F y hy v h0
  have hOrigin := o.cellDecomposition
  have fl := o.twistOp
  have h := fun t (ht : t ∈ U) => hθ (G t) (by
    obtain ⟨Z', ε', p⟩ := o.holomorphicCharts n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := o.hOneLeY6 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pr : ∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h t ht).1
  obtain ⟨b, ι, fr, hθ⟩ := (h y hy).2.2 _ rfl
  obtain ⟨μ, hμ⟩ := (hOrigin.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  have hMap := (h y hy).2.1
  have z : selfOpMatrix b ((K (G y)).endoAction (μ ∘ π (G y))) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  have hm : hasLocalDbarPotential (Z (G y)) μ := fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((hOrigin.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
    obtain ⟨p, hp⟩ := ((pr y hy).holomorphic c).1 hc x hx
    obtain ⟨Y, hY⟩ := hμ.2.1 c p x hc hp
    have hMetric := (pr y hy).metric c p x hc hp
    refine ⟨c, -tangentProjection2 p Y, distancePotential p, fun z => -(pairing2 (p z) (Y z) / pairing2 (p z) (p z)), hμ.2.2 c p Y x hY, ?_, ?_⟩
    · filter_upwards [(fl n N p Y _ hp.2.self_of_nhds.1).2.2.1, hMetric] with z h1 h2
      rwa [h2]
    · filter_upwards [hp.2, hMetric, hY.2.2.1.eventually_analyticAt] with z h1 h2 h3
      refine ⟨ContDiffAt.neg ?_, fun l => ?_⟩
      · simp only [div_eq_mul_inv]
        exact (Smoothness.gram_contDiffAt_of_analytic h1.1.1 h3).mul ((Smoothness.gram_contDiffAt_of_analytic h1.1.1 h1.1.1).inv fun e => h1.2.1.1 (dotProduct_star_self_eq_zero.1 e))
      · rw [Smoothness.dbar_partial_neg, ((fl n N p Y z h1.1).2.2.2.2.2.2.1 h3).1 l, h2]
        simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  have nz : ∀ x, Ω (G y) x ≠ 0 := fun x e => (hMap.compat15.2 (π (G y) x)).1 (by rw [← hMap.pow, e, zero_pow ha.ne'])
  obtain ⟨w, f, hw⟩ := o.selection3 n a _ _ _ _ _ hMap μ (o.boundedForms n _ 𝒢 _ (K (G y)) _ b fr (μ ∘ π (G y)) (Ω (G y)) hMap.top nz z
    (((o.flatCharts n a _ _ _ _ _ hMap).2.2.2.2.1 μ).2.2 hm))
  exact o.analyticLiftExtension n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties2.OperatorModel
