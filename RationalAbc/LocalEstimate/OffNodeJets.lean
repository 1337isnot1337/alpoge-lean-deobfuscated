import RationalAbc.LocalEstimate.JetCancellation

/-!
# Evaluating the jets away from the nodes

At a finite query t away from the nodes, the common denominator
D = ∏ᵥ (X − bᵥ)^(2R) evaluates to a unit. When e ≤ 2d+1, evaluating
the monomial shifts adds only scalar multiples of existing values.
When e ≥ 2d+1, D times a constant vector already passes every test.
Its value at t gives surjectivity and the same vector at length
2d+1 witnesses the cleared constraint at every longer length.

This proves the comparison from P.M49581 lines 285–295 for distinct
finite nodes and affine queries over any field. Avoidance makes D(t)
a unit. The long_coefficients conclusion itself holds even at nodes.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {k : ℕ} {b : Fin k → K} {N : Finset (OnePoint K)}
  {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R e f : ℕ}
  (hb : Function.Injective b) (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v)
  (levels : ∀ j, IntegralLevels (z (b j)) R) {t : K} (away : ∀ j, t ≠ b j)

private theorem evaluate_multiple (t : K) {q : K[X]} (bound : e + q.natDegree ≤ f)
    (x : Fin e → M.W) :
    matrixAction M.W (evaluation (t, 1) f) (matrixAction M.W (multiply q e f) x) =
      q.eval t • matrixAction M.W (evaluation (t, 1) e) x := by
  funext r
  cases r
  have h := vectorPolynomial_value t f (matrixAction M.W (multiply q e f) x)
  rw [vectorPolynomial_multiply bound] at h
  exact h.unique (value_polynomial_smul q (vectorPolynomial_value t e x))

private theorem evaluate_span (t : K) (le : e ≤ f) :
    (JetSteps.span N id R ⊥ (fun v => (z v).step) e f).map (evaluation (t, 1) f) ≤
      (constraints N id R ⊥ (fun v => (z v).step) e).map (evaluation (t, 1) e) := by
  rw [Sub.map_le_iff_le_comap3, JetSteps.span, Sub.pow_bot, sup_bot_eq]
  refine iSup_le fun i => ?_
  rintro _ ⟨x, hx, rfl⟩
  apply Sub.mem_comap2.2
  rw [evaluate_multiple t (by rw [natDegree_X_pow]; have := i.2; omega)]
  exact Submodule.smul_mem _ _ ⟨x, hx, rfl⟩

include hb cover levels in
private theorem cleared_constant (length : 2 * (N.card * R) + 1 ≤ e) (x : Fin 1 → M.W) :
    matrixAction M.W (multiply (denominator N id R) 1 e) x ∈
      (constraints N id R ⊥ (fun v => (z v).step) e).1 := by
  have bound : 1 + (denominator N id R).natDegree ≤ e := by
    have := denominator_degree hb cover R
    omega
  apply constraints_of_polynomial hb cover
    (w := (embedPolynomial (halfModulus b (fun _ => R)))⁻¹ •
      (embedPolynomial (denominator N id R) • vectorPolynomial K 1 x))
  · exact fun v => cleared_pass hb cover levels v x
  rw [vectorPolynomial_multiply bound, smul_inv_smul₀ (embed_ne_zero (halfModulus_ne_zero _ _))]

private theorem constant_value (t : K) (x : Unit → M.W) :
    matrixAction M.W (evaluation (t, 1) 1) (fun _ => x ()) = x := by
  funext r
  cases r
  simp [matrixAction_apply, evaluation]

include hb cover levels in
theorem long_coefficients (length : 2 * (N.card * R) + 1 ≤ e) (t : K) :
    (coefficients N id R ⊥ (fun v => (z v).step) e).map (evaluation (t, 1) e) = ⊤ := by
  apply top_unique
  intro x _
  let d := N.card * R
  let D := denominator N id R
  let y : Fin 1 → M.W := fun _ => x ()
  let m := 2 * d + 1
  have small : 1 + D.natDegree ≤ m := by
    have := denominator_degree hb cover R
    unfold m d D
    omega
  have inc : 1 + (1 : K[X]).natDegree ≤ e := by rw [natDegree_one]; omega
  refine ⟨matrixAction M.W (multiply (1 : K[X]) 1 e) y, ?_, ?_⟩
  · rw [coefficients, min_eq_right length]
    change matrixAction M.W (multiply D e (e + 2 * d)) (matrixAction M.W (multiply (1 : K[X]) 1 e) y) ∈
      (JetSteps.span N id R ⊥ (fun v => (z v).step) m (e + 2 * d)).1
    have le : m + (1 : K[X]).natDegree ≤ e + 2 * d := by rw [natDegree_one]; unfold m d; omega
    apply polynomial_of_monomials (shift_mem (N := N) (R := R) (z := z)) le
    refine ⟨_, cleared_constant hb cover levels (le_refl m) y, vectorPolynomial_injective K _ ?_⟩
    rw [vectorPolynomial_multiply le, vectorPolynomial_multiply small,
      vectorPolynomial_multiply (Nat.add_le_add_left (denominator_degree hb cover R) e),
      vectorPolynomial_multiply inc, map_one, one_smul, one_smul]
  rw [evaluate_multiple t inc, eval_one, one_smul]
  exact constant_value t x

include hb cover levels away in
theorem off_node_evaluation (e : ℕ) :
    (coefficients N id R ⊥ (fun v => (z v).step) e).map (evaluation (t, 1) e) =
      (constraints N id R ⊥ (fun v => (z v).step) e).map (evaluation (t, 1) e) := by
  let D := denominator N id R
  let d := N.card * R
  have nz : D.eval t ≠ 0 := by
    unfold D
    rw [jet_denominator hb cover]
    exact nonzero_away _ away
  have deg := denominator_degree hb cover R
  rcases le_total e (2 * d + 1) with short | long
  · refine le_antisymm ?_ (Sub.map_mono2 _ (short_inclusion short deg))
    rintro _ ⟨x, hx, rfl⟩
    rw [coefficients, min_eq_left short] at hx
    change matrixAction M.W (multiply D e (e + 2 * d)) x ∈
      (JetSteps.span N id R ⊥ (fun v => (z v).step) e (e + 2 * d)).1 at hx
    apply (Submodule.smul_mem_iff _ nz).1
    rw [← evaluate_multiple t (Nat.add_le_add_left deg e)]
    exact evaluate_span t (Nat.le_add_right e (2 * d)) ⟨_, hx, rfl⟩
  rw [long_coefficients hb cover levels long]
  symm
  apply top_unique
  intro x _
  apply (Submodule.smul_mem_iff _ nz).1
  have le : 1 + D.natDegree ≤ e := by unfold D; unfold d at long; omega
  exact ⟨_, cleared_constant hb cover levels long (fun _ => x ()),
    by rw [evaluate_multiple t le, constant_value t x]⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
