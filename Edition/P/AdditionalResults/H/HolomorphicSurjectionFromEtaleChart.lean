/- Reading edition
Constructs a surjective additive complex parametrization from an étale identity chart,
with discrete kernel spanning the domain over ℝ and locally holomorphic section
evaluations.
-/

import P.AdditionalResults.A.AnalyticChartsForAbelianVarieties
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace Hypotheses.ComplexUniformization

open AbelianVarietyArithmetic Filter Topology CategoryTheory AlgebraicGeometry TorsionInertia ComplexPoints MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_holomorphic_lattice_cover {F : Type} [Field F] {n : ℕ} {A : AbelianVariety3 F} (C : EtaleIdentityChart A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ CoordinateFamily A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).exists_morphism_of_point_map ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).exists_morphism_of_point_map ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).exists_morphism_of_point_map W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, hPt⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = translateWitt o ≫ C.θ := by rw [hPt, specOverMap_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := exists_analytic_etale_chart (n := n) o
  have prodB : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have b1 : e₀.symm 0 = o := by rw [← prodB, e₀.left_inv a1]
  obtain ⟨e, e1, e2, e3⟩ : ∃ e : OpenPartialHomeomorph (affineSpecOver F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (translateWitt w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = translateWitt (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (openEmbedding_affine_chart C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (openEmbedding_affine_chart C.θ), fun _ => rfl⟩
  have hAnalytic2 : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : affineSpecOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      translateWitt (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (translateWitt (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hDataZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := exists_local_chart_transition C.θ h (congrArg hasCompatibleGaloisLift (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hDataZ (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((hDataZ f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(hDataZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart2 e := ⟨e1, by rw [ho, e2, prodB], by
    simp only [e3, mul_affine_points]
    refine hAnalytic2 _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mul_affine_points, Prod.fst_zero, Prod.snd_zero, b1, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := compact_space_of_proper (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := ComplexPoints.reduction_main A
  obtain ⟨u, u1, hLeMul3, hLeU, ⟨k, k1_2, k2, hLower8⟩, -⟩ := exists_exponential_of_compact_group hc hd
  have chainDim : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [k2]; exact (a3 a).differentiableAt)
      hLower8.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ hasCompatibleGaloisLift (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ hasCompatibleGaloisLift (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (hasCompatibleGaloisLift (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := exists_affine_chart_at_point (u z).toMul
    have ev_one_of_mem_open : ∀ᶠ x in 𝓝 0, hasCompatibleGaloisLift (u (z + x)).toMul = specMapOfRingHom (productMap w (e₀.symm (k x))).toRingHom ≫
        hasCompatibleGaloisLift ((translateWitt includeLeft ≫ κ) * (translateWitt includeRight ≫ C.θ)) := k1_2.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, e3, mul_affine_points]; rfl
    obtain ⟨hFirstProduct, hSecondProduct⟩ := eventually_mem_and_eval_diff_at_zero (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (chainDim b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← ev_one_of_mem_open.self_of_nhds, add_zero]; exact hz) s
    have tendsto_complex_line_zero : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(tendsto_complex_line_zero.eventually (ev_one_of_mem_open.and hFirstProduct)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ hSecondProduct)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((tendsto_complex_line_zero.eventually ev_one_of_mem_open).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, hLeMul3, hLeU, key⟩

end Hypotheses.ComplexUniformization
