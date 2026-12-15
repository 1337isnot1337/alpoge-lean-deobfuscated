/- Reading edition
Shows that on a connected finite cover, a nonzero multivariate polynomial evaluated on
independent holomorphic quotients does not vanish identically where another nonzero
holomorphic function is nonvanishing, and assembles a bundled independence property.
-/

import P.GeometricBounds.R.RegularFunctionsAreAlgebraic
import P.GeometricBounds.F.FrobeniusPairWithNonzeroWronskian

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

namespace AlgebraicDependence3

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n}

private theorem exists_nonzero_eval_quotient_of_indep (sh : BranchedDomainBasicProperties) (hU : U.IsConnectedFiniteCover) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.IsRegularAlong (f i)) (hh : U.IsRegularAlong h) (hg : U.IsRegularAlong g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, hxSpec⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (differentiable_mv_polynomial_eval2 q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds hxSpec)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end AlgebraicDependence3

open AlgebraicDependence3 in
theorem connected_cover_indep_assembly : AlgebraicityFromRegularPolynomials := by
  intro sh hShInput n X _ U h hU hh
  refine ⟨fun f hf => not_indep_of_succ_dimension sh hShInput hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have hNotIndep := not_indep_of_succ_dimension sh hShInput hU (regular_mul2 hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (regular_mul2 hg hh) fun i => regular_mul2 (hf i) hg')
  simp only [BranchedDomain.Indep, not_forall, not_exists, not_and, not_not] at hNotIndep
  obtain ⟨Q, hQ, hz⟩ := hNotIndep
  obtain ⟨P, hP, y, hy⟩ := exists_relation_derivative_ne_zero (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := exists_nonzero_eval_quotient_of_indep sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end ArithmeticCore.MilnorWood2.ChartCover2
