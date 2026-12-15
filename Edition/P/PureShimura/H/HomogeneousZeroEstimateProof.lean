/- Reading edition
Combines the chain rule for derivations with vanishing of flat homogeneous evaluations
under a unit Wronskian determinant to prove the homogeneous zero estimate.
-/

import P.PureShimura.D.DifferentialAndWronskianJetBounds
import P.PureShimura.D.DegreeBoundsForAlgebraicElements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.ExpansionCoefficientBounds
open Matrix MvPolynomial

variable {A : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : PointedDifferentialAlgebra A N}
theorem chain_of_normal {σ : Type} [Fintype σ] (d : Derivation ℂ A A) (ψ : σ → A) (F : MvPolynomial σ ℂ) :
    d (aeval ψ F) = ∑ i, aeval ψ (pderiv i F) * d (ψ i) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp => simp [hp, pderiv_X, Pi.single_apply, apply_ite (aeval ψ), add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem eq_zero_of_homogeneous_flat {ψ : Fin (N + 1) → A} (h : IsUnit (R.cVar ψ).det) (e : ℕ) :
    ∀ F : MvPolynomial (Fin (N + 1)) ℂ, F.IsHomogeneous e → R.Flat e (aeval ψ F) → F = 0 := by
  induction e with
  | zero =>
    intro F h1 h2
    have := h2 [] le_rfl
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h1.totalDegree_le)] at this ⊢
    simpa [PointedDifferentialAlgebra.jets] using this
  | succ e ih =>
    intro F h1 h2
    have hEuler := h1.sum_X_mul_pderiv
    have h3 : ∀ j, R.Flat e (((fun i => aeval ψ (pderiv i F)) ᵥ* R.cVar ψ) j) := Fin.cases (by
      have := congrArg (aeval ψ) hEuler
      simp only [map_sum, map_mul, aeval_X, nsmul_eq_mul', mul_comm (ψ _)] at this
      exact fun w hw => (congrArg (R.jets w) this).trans (flat_mul h2 _ w (hw.trans e.le_succ))) fun p w hw =>
        (congrArg (R.jets w) (chain_of_normal (R.d p) ψ F)).symm.trans (h2 (p :: w) (Nat.succ_le_succ hw))
    have h4 : ∀ i, pderiv i F = 0 := fun i => ih _ h1.pderiv fun w hw => by
      have := congrFun (vecMul_vecMul (fun i => aeval ψ (pderiv i F)) (R.cVar ψ) (R.cVar ψ)⁻¹) i
      rw [mul_nonsing_inv _ h, vecMul_one] at this
      exact (congrArg (R.jets w) this).symm.trans ((jets_sum w Finset.univ _).trans
        (Finset.sum_eq_zero fun j _ => flat_mul (h3 j) ((R.cVar ψ)⁻¹ j i) w hw))
    simp only [h4, mul_zero, Finset.sum_const_zero] at hEuler
    exact (smul_eq_zero.1 hEuler.symm).resolve_left e.succ_ne_zero
theorem hom {σ : Type} (ψ : σ → A) {e : ℕ} {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous e) :
    aeval (fun i => Polynomial.C (ψ i) * Polynomial.X) F = Polynomial.C (aeval ψ F) * Polynomial.X ^ e := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ν hν => by simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← h.degree_eq_sum_deg_support hν, map_mul, map_prod, map_pow, mul_assoc, Polynomial.algebraMap_apply]
theorem homogeneous_zero_estimate : HomogeneousZeroEstimate := by
  intro A _ _ N R _ h1 κ _ φ I h2 h3
  let j : MvPolynomial (Fin (N + 1)) ℂ →ₐ[ℂ] Polynomial A := aeval fun i => Polynomial.C ((φ ∘ I) i) * Polynomial.X
  letI := j.toRingHom.toAlgebra
  have key : ∀ (r : MvPolynomial (Fin (N + 1)) ℂ) y, R.Flat r.totalDegree y → Polynomial.C y ∣ j r → r = 0 := fun r y hy h => by
    rw [← sum_homogeneousComponent r] at h ⊢
    refine Finset.sum_eq_zero fun i hi => eq_zero_of_homogeneous_flat (h1 _ h2) i _ (homogeneousComponent_isHomogeneous i r) ?_
    obtain ⟨z, hz⟩ := (Polynomial.C_dvd_iff_dvd_coeff _ _).1 h i
    simp only [j, map_sum, hom _ (homogeneousComponent_isHomogeneous _ r), Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, if_pos hi] at hz
    exact hz ▸ flat_mul (fun w hw => hy w (hw.trans (Nat.le_of_lt_succ (Finset.mem_range.1 hi)))) z
  have al : ∀ a, IsAlgebraic (MvPolynomial (Fin (N + 1)) ℂ) (Polynomial.C (φ a) * Polynomial.X) := fun a => by
    obtain ⟨e, P, P0, hMulBound6, BinaryPolynomial2⟩ := h3 a
    refine ⟨optionEquivLeft ℂ _ P, (map_ne_zero_iff _ (optionEquivLeft ℂ _).injective).2 P0, ?_⟩
    have := hom (fun o : Option _ => φ (o.elim a I)) hMulBound6
    rw [BinaryPolynomial2, map_zero, zero_mul] at this
    exact (DFunLike.congr_fun (ringHom_ext (f := (Polynomial.eval₂RingHom j.toRingHom _).comp (optionEquivLeft ℂ _).toRingEquiv.toRingHom)
      (g := (aeval _).toRingHom) (fun c => by simp [j]) fun o => by cases o <;> simp [j]) P).trans this
  refine (H.AuxiliaryAlgebra.exists_divisible_bounded_polynomial j.commutes (fun r e => key r 0 (fun w _ => (jets_isLinearMap R w).map_zero) (Dvd.intro 0 ((mul_zero _).trans e.symm)))
    al).imp fun c hc e P hMulBound6 BinaryPolynomial2 => by_contra fun hContra => ?_
  have := hc P
  rw [hom φ hMulBound6] at this
  obtain ⟨r, hrDegree, r1, r2⟩ := this (mul_ne_zero (Polynomial.C_ne_zero.2 hContra) (pow_ne_zero _ Polynomial.X_ne_zero))
  exact hrDegree (key r _ (fun w hw => BinaryPolynomial2 w (hw.trans (r1.trans (Nat.mul_le_mul_left c hMulBound6.totalDegree_le)))) (dvd_of_mul_right_dvd r2))

end PureShimura2.heightSubmodule.ExpansionCoefficientBounds
