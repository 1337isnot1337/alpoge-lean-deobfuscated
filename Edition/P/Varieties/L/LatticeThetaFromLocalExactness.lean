/- Reading edition
Shows the Gram pairing of analytic maps is smooth and combines global exactness, pullback
metric facts, model existence and deformation properties to verify the lattice theta
condition.
-/

import P.Varieties.P.ProjectiveVarietyDeformationFramework

set_option autoImplicit false

open Filter Topology
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties2.OperatorModel

theorem Smoothness.gram_contDiffAt_of_analytic {n N : ℕ} {p Y : E n → E N} {z : E n} (hp : AnalyticAt ℂ p z) (hY : AnalyticAt ℂ Y z) : ContDiffAt ℝ ∞ (fun z => pairing2 (p z) (Y z)) z :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => Complex.conjCLE (p z i) * Y z i) fun i _ => (Complex.conjCLE.contDiff.contDiffAt.comp z (contDiffAt_pi.1 (hp.contDiffAt.restrict_scalars ℝ) i)).mul
    (contDiffAt_pi.1 (hY.contDiffAt.restrict_scalars ℝ) i)

theorem Smoothness.dbar_partial_neg {n : ℕ} (l : Fin n) (f : E n → ℂ) (z : E n) : antiholomorphicPartial l (fun z => -f z) z = -antiholomorphicPartial l f z := by
  simp only [antiholomorphicPartial, fderiv_fun_neg, neg_apply, smul_eq_mul]
  ring

theorem lattice_theta_satisfies_of_inputs : KernelImpliesGloballyExact → pullbackMetricFacts → varietyModelExists → deformationClassProperties → nonvanishingVolumeFormExists → DeformationLiftExistence → latticeThetaSatisfiesK := by
  rintro hSmul fl hNormalize hEvalCoeffs hTensorMap cf n N d J _ θ ⟨m, Γ, Z, ε, K, h⟩ k U G F y hy v h0
  have pr : ∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z (G t)) (ε (G t)) := fun t ht => (h _ (hNormalize n N k d 1 0 J U G F t ht)).1
  obtain ⟨b, ι, fr, hθ⟩ := (h _ (hNormalize n N k d 1 0 J U G F y hy)).2 _ rfl
  obtain ⟨μ, hμ⟩ := (hEvalCoeffs.2 n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy v).1
  obtain ⟨e, γ, -, hγ⟩ := F.canonical
  obtain ⟨Ω, hOmegaProp, hOmegaEq⟩ := hTensorMap n N d e J (G y) _ _ (γ y) (pr y hy) (hγ y hy)
  have z : selfOpMatrix b ((K (G y)).endoAction μ) = 0 := Matrix.ext fun i j => by
    have h2 := (smul_eq_zero.1 ((hθ _ μ hμ).symm.trans h0)).resolve_left
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (Nat.cast_pos.2 i.pos))))
    exact congrArg (fun u : EuclideanSpace ℂ _ => u (i, j)) ((map_eq_zero_iff ι ι.injective).1 h2)
  obtain ⟨w, f, hw⟩ := hSmul n _ Γ _ (K (G y)) _ b fr μ Ω hOmegaProp hOmegaEq z fun x => by
    obtain ⟨c, _, hc, hx, -⟩ := ((hEvalCoeffs.1 n N d J (G y) _ _ _ (pr y hy)).2.2 μ hμ).1 x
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
  exact cf n N k d 1 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F pr y hy _ μ w f hμ hw

end ProjectiveVarieties2.OperatorModel
