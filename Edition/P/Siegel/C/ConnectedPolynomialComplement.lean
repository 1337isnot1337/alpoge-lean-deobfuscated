/- Reading edition
Proves the complement of the zero set of a nonzero complex multivariate polynomial is
connected, by restricting the polynomial to complex lines through two points and avoiding
finitely many zeros.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
namespace Siegel2.AnalyticUniformization

noncomputable def linePolynomial4 {d : Type} (h : MvPolynomial d ℂ) (x y : d → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) h

theorem linePolynomial_eval2 {d : Type} (h : MvPolynomial d ℂ) (x y : d → ℂ) (t : ℂ) :
    (linePolynomial4 h x y).eval t = MvPolynomial.eval (x + t • (y - x)) h := by
  unfold linePolynomial4
  rw [← Polynomial.coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply]
  change MvPolynomial.eval (fun i => Polynomial.aeval t
    (Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i))) h = _
  congr 2
  funext i
  simp [mul_comm]

theorem polynomial_complement_connected_proof : PolynomialComplementConnected := by
  intro d _ h hh
  apply IsPathConnected.isConnected
  rw [isPathConnected_iff]
  refine ⟨?_, ?_⟩
  · by_contra hNonzero
    apply hh
    apply MvPolynomial.funext
    intro w
    rw [map_zero]
    by_contra hw
    exact hNonzero ⟨w, hw⟩
  · intro x hx y hy
    have hq : linePolynomial4 h x y ≠ 0 := by
      intro h0
      apply hx
      have h1 := linePolynomial_eval2 h x y 0
      rw [h0] at h1
      simpa using h1.symm
    have hRootsCountable : ({t : ℂ | (linePolynomial4 h x y).IsRoot t} : Set ℂ).Countable :=
      (Polynomial.finite_setOfPred_isRoot hq).countable
    have hrank : 1 < Module.rank ℝ ℂ := Complex.rank_real_complex ▸ Nat.one_lt_ofNat
    have hpc := hRootsCountable.isPathConnected_compl_of_one_lt_rank hrank
    have h0 : (0 : ℂ) ∈ ({t : ℂ | (linePolynomial4 h x y).IsRoot t} : Set ℂ)ᶜ := by
      simpa [Polynomial.IsRoot, linePolynomial_eval2] using hx
    have h1 : (1 : ℂ) ∈ ({t : ℂ | (linePolynomial4 h x y).IsRoot t} : Set ℂ)ᶜ := by
      simpa [Polynomial.IsRoot, linePolynomial_eval2] using hy
    have hj := hpc.joinedIn 0 h0 1 h1
    have hL : Continuous (fun t : ℂ => x + t • (y - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hj' := hj.map hL.continuousOn
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj'
    refine hj'.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    show MvPolynomial.eval (x + t • (y - x)) h ≠ 0
    rw [← linePolynomial_eval2]
    exact ht

end Siegel2.AnalyticUniformization
