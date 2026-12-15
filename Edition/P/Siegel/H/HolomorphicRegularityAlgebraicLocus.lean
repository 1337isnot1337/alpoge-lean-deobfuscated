/- Reading edition
Proves continuity of chart pair evaluation for polynomial coefficients and uses it to
derive that holomorphically regular points lie on an algebraic locus.
-/

import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
import P.AbelianHeights.T.ThetaProductsFramesAndAuxiliaryBounds

set_option autoImplicit false

noncomputable section
namespace Siegel2.Relations2
open ArithmeticCore.AbelianHeights2 MvPolynomial

theorem continuous_chartPairEval2 {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) :
    Continuous fun p : (Fin d → ℂ) × ℂ => nestedEval F p.1 p.2 := by
  simp only [nestedEval, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  exact continuous_finset_sum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

theorem algebraic_locus_of_holomorphic2 : AlgebraicLocusFromHolomorphicRegularity := by
  intro hBase κ _ P h n A hP hA hASpec hBoundA hDegA x hx hxh
  obtain ⟨d, 𝒢, hG⟩ := primitive_element_presentation κ P hP h fun hh => hxh (hx h hh)
  obtain ⟨g1, g2, hComp, hCompAlt, -, hGLe, hDoubleG, hDoubleBound, hRest⟩ := id hG
  have hASubZero : A ⊆ zeroLocus ℂ P := fun a ha p hp => by rw [← hA] at hp; exact hp a ha
  have hd : d ≤ n := by
    by_contra hc
    have hle : n + 1 ≤ d := by omega
    obtain ⟨R, hR, hm⟩ := hASpec fun i => 𝒢.coord (Fin.castLE hle i)
    refine hCompAlt (rename (Fin.castLE hle) R) (fun h0 => hR ?_) (by rw [aeval_rename]; exact hm)
    exact rename_injective _ (Fin.castLE_injective hle) (by rw [h0, map_zero])
  have hconn : IsPreconnected (zeroLocus ℂ P ∩ {x | eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0}) := by
    have h1 := (separable_cover_component_polynomial nonvanishing_locus_connected polynomial_of_linewise_growth
      d 𝒢.eqn 𝒢.additional_joint_input_proof g1 g2 hComp hRest).isPreconnected.image
      (fun p i => nestedEval (𝒢.polys i) p.1 p.2 / eval p.1 𝒢.additional_joint_input_proof)
      (continuousOn_pi.2 fun i => (continuous_chartPairEval2 _).continuousOn.div
        ((MvPolynomial.continuous_eval _).comp continuous_fst).continuousOn fun p hp => hp.1)
    have hinv : ∀ y ∈ zeroLocus ℂ P, eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0 →
        (fun i => nestedEval (𝒢.polys i) (𝒢.coordProjection2 y) (eval y 𝒢.sep) / eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof) = y :=
      fun y hy h0 => funext fun i => by rw [← (hDoubleG y hy h0).2 i, mul_div_cancel_left₀ _ h0]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      exact ⟨(𝒢.coordProjection2 y, eval y 𝒢.sep), ⟨h0, hGLe y hy⟩, hinv y hy h0⟩
    · rintro ⟨⟨s, u⟩, ⟨h0, hu⟩, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := hDoubleBound s u h0 hu
      simp only [hinv y hy h0]
      exact ⟨hy, h0⟩
  have hopen : ∀ y ∈ A, eval (𝒢.coordProjection2 y) 𝒢.additional_joint_input_proof ≠ 0 → y ∈ interior (A ∪ (zeroLocus ℂ P)ᶜ) := by
    intro y hy h0
    obtain ⟨Φ, r, hr, rfl, hΦ, hinj, hm⟩ := hDegA y hy (hDoubleG y (hASubZero hy) h0).1
    obtain ⟨O, hO, hsub⟩ := immersion_image_open_in_zero_locus κ P h d 𝒢 hG (Fin n → ℂ) (by simpa using hd) Φ _ 0
      Metric.isOpen_ball (Metric.mem_ball_self hr) (hBase n κ Φ _ Metric.isOpen_ball hΦ) hinj
      (fun w hw => hASubZero (hm w hw)) h0
    refine mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hO fun z hz => ?_)
    by_cases hz' : z ∈ zeroLocus ℂ P
    · obtain ⟨w, hw, rfl⟩ := hsub ⟨hz', hz⟩
      exact Or.inl (hm w hw)
    · exact Or.inr hz'
  obtain ⟨a, ha, ha0⟩ : ∃ a ∈ A, eval (𝒢.coordProjection2 a) 𝒢.additional_joint_input_proof ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hCompAlt 𝒢.additional_joint_input_proof hComp ?_
    rw [← hA]
    intro a ha
    rw [← hc a ha, ← AlgHom.comp_apply, comp_aeval]
    rfl
  have hsub : zeroLocus ℂ P ∩ {x | eval (𝒢.coordProjection2 x) 𝒢.additional_joint_input_proof ≠ 0} ⊆ closure A := by
    intro y hy
    by_contra hc
    obtain ⟨z, hz, hzMem, hzNotMem⟩ := hconn _ (closure A)ᶜ isOpen_interior isClosed_closure.isOpen_compl
      (fun z hz => by
        by_cases hz' : z ∈ closure A
        · exact Or.inl (hopen z (hBoundA z hz' (hDoubleG z hz.1 hz.2).1) hz.2)
        · exact Or.inr hz')
      ⟨a, ⟨hASubZero ha, ha0⟩, hopen a ha ha0⟩ ⟨y, hy, hc⟩
    exact hzNotMem (subset_closure ((interior_subset hzMem).resolve_right fun hn => hn hz.1))
  exact hBoundA x (closure_minimal hsub isClosed_closure (generic_locus_dense κ P h d 𝒢 hP hG hx)) hxh

end Siegel2.Relations2
