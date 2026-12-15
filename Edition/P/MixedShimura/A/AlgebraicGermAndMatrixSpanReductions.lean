/- Reading edition
Combines polynomial preparation and algebraic germ results with a matrix derivative
identity to establish local constancy and propagation of block vector spans.
-/

import P.MixedShimura.A.AlgebraicAnalyticUniformizationConditions
import P.Siegel.M.MatrixDerivativeFunctionals
import P.MixedShimura.D.DirectionalDerivativesAndLocalConstancy
import P.MixedShimura.P.PolydiscCauchyFormulaAndAnalyticity

set_option autoImplicit false

noncomputable section
namespace MixedShimura2.AnalyticUniformization.Q
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization

theorem analyticity_and_normal_sums : AnalyticityAndNormalSums := fun _ _ f D ho hf => analyticOnNhd_of_differentiableOn3 f D ho hf

theorem polynomial_bezout_preparation : PolynomialBezoutPreparation := by
  intro d ι _ K P hP
  obtain ⟨Q, h, h0, h1, h2⟩ := exists_squarefree_companions (K := K) P hP
  exact ⟨⟨Q, h, h0, fun j => (h2 j).1, fun j => let ⟨u, v, _, _, e⟩ := (h2 j).2.2.2; ⟨u, v, e⟩⟩, h1,
    fun j => (h2 j).2⟩

theorem hExistsDirection : AnalyticRingFromPreparation := fun _ _ _ _ K a ha =>
  ⟨algebraicGermRing K a, fun _ => Iff.rfl, fun _ h => const_mem8 h, coord_mem, fun _ h =>
    ⟨partial_deriv_mem ha h, inv_mem6 h, eventually_zero_of_vanish ha h, derivation_eq_fderiv ha h⟩⟩

theorem matrix_basis_of_analytic_ring : MatrixBasisFromAnalyticRing := fun _ _ _ _ _ _ _ ω ha h => exists_local_algebraic_matrix_basis ha ω h

theorem mem_top_iff_analytic_local_relation {d : Type} [Fintype d] {a : d → ℂ} {ψ : (d → ℂ) → ℂ} :
    ψ ∈ algebraicGermRing ⊤ a ↔ AnalyticAt ℂ ψ a ∧ ∃ D ∈ 𝓝 a, isAlgebraicFunction D ψ :=
  and_congr_right fun _ => ⟨fun ⟨P, h0, _, h⟩ => ⟨_, h, P, h0, fun _ k => k⟩,
    fun ⟨_, hD, P, h0, h⟩ => ⟨P, h0, fun _ _ => trivial, mem_of_superset hD h⟩⟩

theorem local_constancy_of_analytic_ring : LocalConstancyFromAnalyticRing := fun _ _ _ _ _ _ _ ha hξ hC _ h1 h2 h3 => locally_constant_of_deriv_vanish ha hξ hC (mem_top_iff_analytic_local_relation.2 ⟨h1, h2⟩) h3

theorem block_vector_sum_zero_iff_deriv_zero {d n : Type} [Fintype d] [DecidableEq d] [Fintype n] [DecidableEq n] (c : (d → ℂ) → Matrix n n ℂ)
    {w : d → ℂ} (h : (c w).det ≠ 0) (z : d → ℂ) : ∑ i, z i • logDeriv2 c i w = 0 ↔ hNoPrimeFactor ℂ c w z = 0 := by
  have e : ∑ i, z i • logDeriv2 c i w = hNoPrimeFactor ℂ c w z * (c w)⁻¹ := by
    simp only [logDeriv2, ← Matrix.smul_mul, ← Finset.sum_mul]
    congr 1
    ext p q
    rw [Matrix.sum_apply]
    exact (apply_eq_sum_smul_single (fderiv ℂ (fun y => c y p q) w) z).symm
  rw [e]
  refine ⟨fun k => ?_, fun k => by rw [k, Matrix.zero_mul]⟩
  rw [← nonsing_inv_mul_cancel_right (c w) (hNoPrimeFactor ℂ c w z) h.isUnit, k, Matrix.zero_mul]

theorem derivation_kernel_of_local_constancy : DerivationKernelReduction := by
  intro u1 _ _ d n ι _ _ _ _ K a c D s μ ha hK hc h0 hr hμ hD ψ h1 h2 h3
  refine locally_constant_of_kernel_vanish ha D hK (logDeriv2 c) s μ hr hμ (fun j => (block_vector_sum_zero_iff_deriv_zero c h0 _).2 (hD j)) (mem_top_iff_analytic_local_relation.2 ⟨h1, h2⟩) ?_
  filter_upwards [h3, (((u1 ℂ _ {a}).2.2 n c hc).1 a rfl).continuousAt.eventually_ne h0] with w k1_2 k2 z hz
  exact k1_2 z ((block_vector_sum_zero_iff_deriv_zero c k2 z).1 hz)

theorem block_vector_span_propagation : SpanPropagationReduction := by
  intro _ _ _ hUniform d n _ _ _ _ c D a s μ ho hc ha hAnalyticUniv h0 hN hr hμ hD
  obtain ⟨hScaledNOneLe, hANOneLeCap, -⟩ := hUniform d n c D ho hAnalyticUniv h0
  have mem : ∀ w ∈ D, ∀ j, logDeriv2 c j w ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a) := by
    intro w hw j
    refine mem_of_annihilators_vanish _ _ fun ν hν => ?_
    have := annihilator_persists_locally (logDeriv2 c) s μ (fun l i => by
      simp only [linearFunctional_eq_sum_entries l (logDeriv2 c i _)]
      exact finite_sum_mem_analytic_ring _ fun p => finite_sum_mem_analytic_ring _ fun q => mul_mem_analytic_ring (mem_top_iff_analytic_local_relation.2 ⟨hScaledNOneLe i p q a ha, hN i p q⟩) (const_mem8 trivial))
      (mem_of_superset (ho.mem_nhds ha) fun y hy l i => ⟨(analyticAt_linearFunctional_comp l fun p q => hScaledNOneLe i p q y hy).differentiableAt,
        fun k => by
          rw [fderiv_linearFunctional_comp l fun p q => (hScaledNOneLe k p q y hy).differentiableAt,
            fderiv_linearFunctional_comp l fun p q => (hScaledNOneLe i p q y hy).differentiableAt, ← map_sub, hANOneLeCap y hy]⟩) hr hμ
      (fun ψ h1 h2 => hD ψ (mem_top_iff_analytic_local_relation.1 h1).1 (mem_top_iff_analytic_local_relation.1 h1).2 (by
        filter_upwards [h2, ho.mem_nhds ha] with y k1_2 k2 z hz
        exact k1_2 z ((block_vector_sum_zero_iff_deriv_zero c (h0 y k2) z).2 hz))) ν fun i => hν _ (Submodule.subset_span ⟨i, rfl⟩)
    exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun y => ν (logDeriv2 c j y))
      (fun y hy => analyticAt_linearFunctional_comp ν fun p q => hScaledNOneLe j p q y hy) hc ha (this.mono fun y k => k j) hw
  refine ⟨?_, mem⟩
  have hMemSpan : ∀ j z, hNoPrimeFactor ℂ (logDeriv2 c j) a z ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a) := fun j z =>
    matrixDeriv_mem_of_eventually_sub_mem _ (fun p q => (hScaledNOneLe j p q a ha).differentiableAt) 0
      (mem_of_superset (ho.mem_nhds ha) fun y hy => by simpa using mem y hy j) z
  have k : ∀ x : Matrix n n ℂ, (∀ j, x * logDeriv2 c j a - logDeriv2 c j a * x ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a)) →
      ∀ y ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a),
        x * y - y * x ∈ Submodule.span ℂ (Set.range fun i => logDeriv2 c i a) := fun x h =>
    show Submodule.span ℂ (Set.range fun i => logDeriv2 c i a) ≤ Submodule.comap
        (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x) (Submodule.span ℂ (Set.range fun i => logDeriv2 c i a)) from
      Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h j)
  refine fun x hx => k x fun j => ?_
  have := neg_mem (k (logDeriv2 c j a) (fun i => hANOneLeCap a ha j i ▸ sub_mem (hMemSpan _ _) (hMemSpan _ _)) x hx)
  rwa [neg_sub] at this

end MixedShimura2.AnalyticUniformization.Q
