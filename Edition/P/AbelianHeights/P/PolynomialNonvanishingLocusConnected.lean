/- Reading edition
Proves the complement of the zero set of a nonzero complex multivariate polynomial is
connected, by restricting to complex lines where only finitely many zeros can obstruct a
path.
-/

module
public import P.AbelianHeights.P.PresentationConnectivityStatements

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private def restrictToLine3 {d : ℕ} (D : MvPolynomial (Fin d) ℂ) (x v : Fin d → ℂ) :
    Polynomial ℂ :=
  aeval (fun i => Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) D

private theorem restrict_to_line_eval2 {d : ℕ} (D : MvPolynomial (Fin d) ℂ) (x v : Fin d → ℂ)
    (z : ℂ) : (restrictToLine3 D x v).eval z = eval (x + z • v) D := by
  unfold restrictToLine3
  induction D using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, aeval_X, map_mul, eval_X]
    congr 1
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

private theorem joinedIn_nonvanishing_locus {d : ℕ} (D : MvPolynomial (Fin d) ℂ) {x y : Fin d → ℂ}
    (hx : eval x D ≠ 0) (hy : eval y D ≠ 0) :
    JoinedIn {s : Fin d → ℂ | eval s D ≠ 0} x y := by
  have hp : restrictToLine3 D x (y - x) ≠ 0 := by
    intro h
    apply hx
    have := restrict_to_line_eval2 D x (y - x) 0
    rw [h] at this
    simpa using this.symm
  have hRootsCountable : {z : ℂ | (restrictToLine3 D x (y - x)).IsRoot z}.Countable :=
    (Polynomial.finite_setOfPred_isRoot hp).countable
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconn := hRootsCountable.isPathConnected_compl_of_one_lt_rank hrank
  have h0 : (0 : ℂ) ∈ {z : ℂ | (restrictToLine3 D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, restrict_to_line_eval2, hx]
  have h1 : (1 : ℂ) ∈ {z : ℂ | (restrictToLine3 D x (y - x)).IsRoot z}ᶜ := by
    simp [Polynomial.IsRoot, restrict_to_line_eval2, hy]
  have hj := (hconn.joinedIn 0 h0 1 h1).map
    (f := fun z : ℂ => x + z • (y - x)) (by fun_prop)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at hj
  refine hj.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  simpa [Polynomial.IsRoot, restrict_to_line_eval2] using hz

public theorem nonvanishing_locus_connected : PolynomialComplementConnected2 := by
  intro d D hD
  have hNonvanishing : {s : Fin d → ℂ | eval s D ≠ 0}.Nonempty := by
    by_contra h
    apply hD
    apply MvPolynomial.funext
    intro s
    by_contra hs
    exact h ⟨s, by simpa using hs⟩
  refine (isPathConnected_iff.2 ⟨hNonvanishing, fun x hx y hy => ?_⟩).isConnected
  exact joinedIn_nonvanishing_locus D hx hy

end ArithmeticCore.AbelianHeights2
