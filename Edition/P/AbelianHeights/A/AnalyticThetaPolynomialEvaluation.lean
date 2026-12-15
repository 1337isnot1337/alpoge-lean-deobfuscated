/- Reading edition
Shows polynomial expressions in entire functions remain analytic and rewrites pointwise
evaluation, then uses this analyticity for theta functions to derive a conditional
consequence stated via undefined predicates.
-/

module
public import P.AbelianHeights.R.RegularFormChartExpansionAssembly

public section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private theorem analytic_eval_poly_of_analytic {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (hf : ∀ c, AnalyticOnNhd ℂ (f c) Set.univ)
    (Q : MvPolynomial σ L) :
    AnalyticOnNhd ℂ (fun z => eval₂ i (fun c => f c z) Q) Set.univ := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq =>
    simp only [eval₂_add]
    exact fun z hz => (hp z hz).add (hq z hz)
  | mul_X p n hp =>
    simp only [eval₂_mul, eval₂_X]
    exact fun z hz => (hp z hz).mul (hf n z hz)

private theorem eval2Hom_const_comp_apply {g : ℕ} {σ L : Type} [Field L] (i : L →+* ℂ)
    (f : σ → (Fin g → ℂ) → ℂ) (Q : MvPolynomial σ L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q z = eval₂ i (fun c => f c z) Q :=
  eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) f Q

theorem theta_poly_analytic_consequence : aeNonzero_of_analytic := by
  intro hAn hAnalytic g M τ hτ L _ i Q hQ
  have hNonvanishApp := analytic_eval_poly_of_analytic i (fun c z => thetaSeries M τ z c)
    (fun c => hAn g M τ hτ c) Q
  have hExistsZ : ∃ z, eval₂ i (fun c => thetaSeries M τ z c) Q ≠ 0 := by
    by_contra hcon
    simp only [ne_eq, not_exists, not_not] at hcon
    apply hQ
    rw [thetaRelationIdeal, RingHom.mem_ker]
    funext z
    rw [eval2Hom_const_comp_apply]
    exact hcon z
  have hAeNonzero := hAnalytic g _ hNonvanishApp hExistsZ
  rw [ae_iff]
  simpa using hAeNonzero

end ArithmeticCore.AbelianHeights2
