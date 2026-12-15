import RationalAbc.LocalEstimate.SectionConstraints

/-!
# Cancelling a local parameter

Suppose a polynomial vector equals X − s times a rational vector w
regular at s. At other finite points w is regular by direct division.
The degree bound at infinity drops by one. The coordinate argument
used for a short section recovers w as a polynomial vector with
this smaller bound.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

-- Project 11 · P.M28492 · lines 42–52
/-- Dual coordinates reduce uniqueness to divisibility of a constant
polynomial by X − c. -/
theorem HasValue.unique {c : K} {w : RatFunc K ⊗[K] W} {x y : W}
    (h : HasValue c w x) (h' : HasValue c w y) : x = y := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, eq⟩ := h'
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have e := congrArg (extendFunctional φ) eq
  simp only [map_add, map_smul, extendFunctional_tmul, smul_eq_mul, RatFunc.smul_eq_C_mul, mul_one] at e
  have div : (X - C c) ^ 1 ∣ C (φ (x - y)) := by
    refine factor_of_regular (sub_mem (regular_of_functional φ hv) (regular_of_functional φ hu)) ?_
    simp only [pow_one, map_sub, RatFunc.algebraMap_C]
    unfold parameter
    linear_combination e
  rw [pow_one] at div
  simpa [IsRoot] using (dvd_iff_isRoot.1 div)

-- Coefficients are determined by their images under all base-field functionals.
theorem vectorPolynomial_injective (K : Type) [Field K] {W : Type} [AddCommGroup W] [Module K W]
    (e : ℕ) : Function.Injective (vectorPolynomial K (W := W) e) := by
  intro x y h
  funext i
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  have eq := congrArg (extendFunctional φ) h
  rw [vectorPolynomial_sum, vectorPolynomial_sum, extendFunctional_sum, extendFunctional_sum] at eq
  have coeff := congrArg (fun p : K[X] => p.coeff i) (RatFunc.algebraMap_injective K eq)
  rw [map_sub, sub_eq_zero]
  simpa [finsetSum_coeff, coeff_X_pow, Fin.val_inj] using coeff

-- Alternative cancellation argument for P.M77634 lines 83–97.
set_option maxHeartbeats 600000 in
theorem cancel_parameter [IsAlgClosed K] {s : K} {w : RatFunc K ⊗[K] W}
    (reg : w ∈ regularVectors (s : OnePoint K) (⊤ : Submodule K W))
    {e : ℕ} (y : Fin (e + 1) → W) (eq : parameter s • w = vectorPolynomial K (e + 1) y) :
    ∃ x : Fin e → W, w = vectorPolynomial K e x ∧
      matrixAction W (multiply (X - C s) e (e + 1)) x = y := by
  have div : w = (parameter s)⁻¹ • vectorPolynomial K (e + 1) y := by
    rw [← eq, inv_smul_smul₀ (parameter_ne_zero s)]
  have all (r : K) : w ∈ regularVectors (r : OnePoint K) (⊤ : Submodule K W) := by
    rcases eq_or_ne r s with rfl | ne
    · exact reg
    rw [div]
    refine regular_smul (r := (parameter s)⁻¹) ?_ (value_regular (vectorPolynomial_value r (e + 1) y))
    rw [mem_regularAlgebra, ← embed_parameter]
    have hh : (X - C s).eval r ≠ 0 := by rw [eval_sub, eval_X, eval_C]; exact sub_ne_zero.2 ne
    simpa only [map_one, one_div] using regular_quotient 1 hh
  have atInfinity : ((RatFunc.X : RatFunc K) ^ (1 - (e : ℤ)) * (embedPolynomial 1)⁻¹) • w ∈
      regularVectors OnePoint.infty (⊤ : Submodule K W) := by
    rw [map_one, inv_one, mul_one, div, vectorPolynomial_sum, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv, ← embed_parameter]
    refine regular_tensor (regular_at_infty _ (X_sub_C_ne_zero s) ?_) trivial
    rw [natDegree_X_pow, natDegree_X_sub_C]
    omega
  obtain ⟨x, hx⟩ := polynomial_reconstruction w all (q := 1) one_ne_zero (c := 1 - (e : ℤ))
    (e := e) (by rw [natDegree_one]; omega) atInfinity
  refine ⟨x, hx.symm, vectorPolynomial_injective K _ ?_⟩
  rw [vectorPolynomial_multiply (by rw [natDegree_X_sub_C]), embed_parameter, hx, eq]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
