import RationalAbc.LocalEstimate.ClearedSections

/-!
# Closing the shifted jet spaces under multiplication

For each fixed e we need a family indexed by a second length f.
The generators use min e (2d+1), where d is the sum of the radii.
The shifted span uses length f + 2d, enough for a denominator of
degree at most 2d and at least the generator length when f ≥ 1.
A monomial advances a shift by its exponent. We extend this to
polynomials and commute multiplication past the denominator.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {N : Finset (OnePoint K)} {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R : ℕ}

-- Project 11 · P.M91655 · lines 32–33
/-- On the diagonal this gives `JetSteps.coefficients`. -/
def coefficientFamily (N : Finset (OnePoint K)) (R : ℕ)
    (z : OnePoint K → LatticeFiltration (M.Sub Unit)) (e f : ℕ) : M.Sub (Fin f) :=
  let d := N.card * R
  (JetSteps.span N id R ⊥ (fun v => (z v).step) (min e (2 * d + 1)) (f + 2 * d)).comap2
    (multiply (denominator N id R) f (f + 2 * d))

-- Project 11 · P.M56262 · lines 180–190, restricted to a fixed pair of lengths.
theorem polynomial_of_monomials {e f : ℕ} {A : M.Sub (Fin e)} {B : M.Sub (Fin f)}
    (monomial : ∀ i : ℕ, e + i ≤ f → A.map (multiply (X ^ i) e f) ≤ B)
    {q : K[X]} (bound : e + q.natDegree ≤ f) : A.map (multiply q e f) ≤ B := by
  have eq : multiply q e f =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • multiply (X ^ i) e f := by
    ext r j
    conv_lhs => rw [multiply, q.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    simp [Matrix.sum_apply, multiply, mul_assoc]
  rintro _ ⟨x, hx, rfl⟩
  have sum (t : ℕ → Matrix (Fin f) (Fin e) K) (s : Finset ℕ) :
      matrixAction M.W (∑ i ∈ s, t i) x = ∑ i ∈ s, matrixAction M.W (t i) x := by
    funext j
    simp only [Finset.sum_apply, matrixAction_apply, Matrix.sum_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [eq, sum]
  refine B.1.sum_mem fun i hi => ?_
  rw [matrixAction_smul_apply]
  exact B.1.smul_mem _ (monomial i (by have := Finset.mem_range.1 hi; omega) ⟨x, hx, rfl⟩)

theorem shift_mem {e f : ℕ} (i : ℕ) (bound : e + i ≤ f) :
    (constraints N id R ⊥ (fun v => (z v).step) e).map (multiply (X ^ i) e f) ≤
      JetSteps.span N id R ⊥ (fun v => (z v).step) e f := by
  rw [JetSteps.span, Sub.pow_bot, sup_bot_eq]
  exact le_iSup (fun j : Fin (f - e + 1) =>
    (constraints N id R ⊥ (fun v => (z v).step) e).map
      (multiply (X ^ (j : ℕ)) e f)) ⟨i, by omega⟩

-- The shift argument used by P.M49581 lines 229–233.
theorem span_multiples {e f g : ℕ} (length : e ≤ f)
    {q : K[X]} (bound : f + q.natDegree ≤ g) :
    (JetSteps.span N id R ⊥ (fun v => (z v).step) e f).map (multiply q f g) ≤
      JetSteps.span N id R ⊥ (fun v => (z v).step) e g := by
  apply polynomial_of_monomials _ bound
  intro i hi
  rw [Sub.map_le_iff_le_comap3, JetSteps.span, Sub.pow_bot, sup_bot_eq]
  refine iSup_le fun j => ?_
  rintro _ ⟨x, hx, rfl⟩
  have hj : e + (j : ℕ) ≤ f := by have := j.2; omega
  have total : e + ((j : ℕ) + i) ≤ g := by omega
  apply Sub.mem_comap2.2
  apply shift_mem _ total
  refine ⟨x, hx, vectorPolynomial_injective K _ ?_⟩
  rw [vectorPolynomial_multiply (by rwa [natDegree_X_pow]),
    vectorPolynomial_multiply (by rwa [natDegree_X_pow]),
    vectorPolynomial_multiply (by rwa [natDegree_X_pow]),
    pow_add, map_mul, smul_smul, mul_comm]

-- New multiplier proof using the commutation in P.M49581 lines 203–208.
theorem coefficient_multiples (z : OnePoint K → LatticeFiltration (M.Sub Unit))
    (e : ℕ) (deg : (denominator N id R).natDegree ≤ 2 * (N.card * R)) :
    AdmitsMultiples (coefficientFamily N R z e) := by
  intro q f g bound
  rintro _ ⟨x, hx, rfl⟩
  rcases eq_or_ne f 0 with rfl | hf
  · have zero : x = 0 := Subsingleton.elim _ _
    rw [zero, map_zero]
    exact zero_mem _
  let d := N.card * R
  have le : min e (2 * d + 1) ≤ f + 2 * d := by omega
  have h : f + 2 * d + q.natDegree ≤ g + 2 * d := by omega
  apply Sub.mem_comap2.2
  apply span_multiples (N := N) (R := R) (z := z) le h
  refine ⟨_, Sub.mem_comap2.1 hx, vectorPolynomial_injective K _ ?_⟩
  have bound_d (n : ℕ) : n + (denominator N id R).natDegree ≤ n + 2 * d := by
    exact Nat.add_le_add_left deg _
  rw [vectorPolynomial_multiply h, vectorPolynomial_multiply (bound_d f),
    vectorPolynomial_multiply (bound_d g), vectorPolynomial_multiply bound,
    smul_smul, smul_smul, mul_comm]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
