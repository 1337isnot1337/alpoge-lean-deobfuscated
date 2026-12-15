/- Reading edition
Interpolates a family of monic univariate polynomials whose specializations are
multivariate polynomials into a polynomial over multivariate polynomials, and combines
cover and Liouville hypotheses to assemble regular function closure properties.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace RegularFunctionAlgebra

theorem exists_mv_polynomial_poly_eval_eq {n d : ℕ} {S : Set (ComplexVec n)} {F : ComplexVec n → ℂ → ℂ}
    (hF : ∀ ξ ∈ S, ∃ y : Fin d → ℂ, ∀ s, F ξ s = ∏ i, (s - y i))
    (hQ : ∀ s, ∃ Q : MvPolynomial (Fin n) ℂ, ∀ ξ ∈ S, F ξ s = MvPolynomial.eval ξ Q) :
    ∃ P : Polynomial (MvPolynomial (Fin n) ℂ), ∀ ξ ∈ S, ∀ s, P.eval₂ (MvPolynomial.eval ξ) s = F ξ s := by
  classical
  choose Q hQ using hQ
  set v : Fin (d + 1) → ℂ := fun j => (j : ℕ)
  have hVInj : Set.InjOn v (Finset.univ : Finset (Fin (d + 1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  refine ⟨∑ j, Polynomial.C (Q (v j)) * (Lagrange.basis Finset.univ v j).map MvPolynomial.C, fun ξ hξ s => ?_⟩
  obtain ⟨y, hy⟩ := hF ξ hξ
  set G : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (y i)) with hG
  have hGEval : ∀ t, G.eval t = F ξ t := fun t => by simp [hG, hy, Polynomial.eval_prod]
  have hDegLt : G.degree < (Finset.univ : Finset (Fin (d + 1))).card := by
    rw [hG, Polynomial.degree_prod]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
    exact_mod_cast Nat.lt_succ_self d
  have hC : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id ℂ := RingHom.ext fun c => by simp
  rw [← hGEval s, Lagrange.eq_interpolate hVInj hDegLt, Lagrange.interpolate_apply, Polynomial.eval₂_finsetSum,
    Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_map, hC, Polynomial.eval₂_id, Polynomial.eval_mul,
    Polynomial.eval_C, hGEval, hQ _ ξ hξ]

end RegularFunctionAlgebra

theorem regular_function_algebra_assembly : RegularPolynomialFactsFromLiouville := by
  intro sh li n X _ U hU
  refine ⟨regular_eval_proj, fun f g hf hg => ⟨regular_add hf hg, regular_mul2 hf hg⟩, fun f g => regular_congr,
    fun f hf => ?_⟩
  obtain ⟨hFProp, a, C, hC⟩ := hf
  refine ⟨a, RegularFunctionAlgebra.exists_mv_polynomial_poly_eval_eq (d := U.indexWeight) (S := {ξ | MvPolynomial.eval ξ U.Δ ≠ 0})
    (F := fun ξ s => ∏ᶠ x ∈ U.stableLead ξ, (s - MvPolynomial.eval ξ U.Δ ^ a * f x)) (fun ξ hξ => ?_) fun s => ?_⟩
  · obtain ⟨r, hr, σ, -, -, hσ⟩ := exists_ball_sections_bij_on_fibers sh hU hξ
    exact ⟨fun i => MvPolynomial.eval ξ U.Δ ^ a * f (σ i ξ), fun s =>
      finprod_eq_prod_of_bij_on (hσ ξ (mem_ball_self hr)) _⟩
  · obtain ⟨Q, hQ⟩ := fiber_prod_eq_polynomial sh li hU
      (f := fun x => s - MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
      (holomorphic_sub (holomorphic_const s) (holomorphic_mul (holomorphic_pow (holomorphic_eval_proj U.Δ) a) hFProp)) (m := a * (U.Δ.totalDegree + 1))
      (C := ‖s‖ + C) fun x hx => by
        have h₁ : 1 ≤ (1 + normSq2 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := one_le_pow₀ (one_le_one_add_sum_norm_sq _)
        have h₂ := hC x hx
        have h₃ := norm_sub_le s (MvPolynomial.eval (U.p x) U.Δ ^ a * f x)
        rw [norm_mul, norm_pow] at h₃
        nlinarith [norm_nonneg s]
    refine ⟨Q, fun ξ hξ => (finprod_mem_congr rfl fun x hx => ?_).trans (hQ ξ hξ)⟩
    rw [show U.p x = ξ from hx.2]

end ArithmeticCore.MilnorWood2.ChartCover2
