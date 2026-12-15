/- Reading edition
Combines boundedness of Frobenius primes, automorphism properties, theta invariance, chart
analyticity, valuation criteria and modular algebraicity to establish the valuation lower
bound statement.
-/

import P.PureShimura.C.ConeEquationsAndChartLifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.S
open Matrix Complex Filter Topology MvPolynomial
open EntrywiseAnalyticAt (domainActionMatrix)
open EntrywiseAnalyticAt.P (E relMatrix chart_single_step_contraction chart2 integral_automorph_props arithmeticAction_mem_of_terms base_point_mem_domain)
variable {D : Datum2} (K : LocalAlgebraicChart D) {x y : Vec2 D.n ℝ} {f : ComplexFunction2 D} {k m r : ℕ} {S : Set (Vec2 D.n ℝ)} {s : ℂ}

theorem valuation_lower_bound_proof (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (it : ChartAnalyticityLaws) (valuation_criterion_of_bound : valuationModelCriterion) (hyPolar : AdaptedProfileScheme) (rk : ModularAlgebraicityLaws) : ValuationLowerBound2 := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := hyPolar D K k r θ bs
  obtain ⟨⟨m, G⟩, hMem, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := compatible_and_exists_form K ch idealUnit it valuation_criterion_of_bound hyPolar bs (g1 _ hMem)
  obtain ⟨R, hR⟩ := weightLevelSet K valuation_criterion_of_bound Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one domain_open_rel_self ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [kerFixedField] at c
  have hU : ∀ j, IsSupportedAnalytic K.V (1, K.cd y) (analytic_inputs K k m θ G 1) (analytic_inputs K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have hEval := cone_mem_nhds K domain_open_rel_self hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ Support2 (1, K.cd y) (analytic_inputs K k m θ G 1) := fun i => Support2.mem_self (U := analytic_inputs K k m θ G 1) (.inl i)
  have hHatEq : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => hat_at_chart K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => orbitPoint hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, hLast⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ natSmulCancels K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [hHatEq s x hx, hat_at_chart K hx, hat_at_chart K hx, pow_mul, pow_mul]
      refine ⟨?_, ((hLast _ x hx).2 ()).2⟩
      rw [(hLast _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [EntrywiseAnalyticAt.certificateBoxes, EntrywiseAnalyticAt.P.arithmeticAction_one_apply, show domainActionMatrix D 1 = 1 from L.cast_integral_matrix_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn hx]
      simp
    obtain ⟨U, u1, hUSpec⟩ := exists_root_of_pow_eq hU mt (hat_analyticAt_chart K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono hEval e) (derivative_ne_zero_of_simple_root a3 (by
      simpa only [hHatEq 1 y hy, one_pow, one_mul] using (hLast 1 y hy).1) (e _ (mem_of_mem_nhds hEval)).1)
    exact orbitPoint u1 hUSpec
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ hMem)).2.2 a).2 l b).2.2 j G' h' :)
  refine Support2.congr (mul_mem (Support2.mem_self (.inr (.inr ()))) (left_auxiliary_condition_proof (fun l => Support2.mem_self (.inr (.inl (a, l)))) fun l => eval_mem_subalgebra mt (P l))) ?_
  have hDetAnalytic : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (det_adjugate_mem_subalgebra (𝓡 := analyticAtSubalgebra2 _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => hat_analyticAt_chart K hy ((ho y hy).2 i j)).1
  filter_upwards [hEval, hDetAnalytic.continuousAt.eventually_ne (by rwa [hat_matrix_at_chart K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, weightedColumnBlocks, Sum.elim_inr, Sum.elim_inl, hat_matrix_at_chart K hx, hHatEq s x hx, eval_smul_of_isHomogeneous9 (p1 _), ← p2 _ x hx] at n ⊢
  simp only [hat_at_chart K hx]
  exact entry_eq_adjugate_formula n _ a b

end PureShimura2.scaleFactor5.S
