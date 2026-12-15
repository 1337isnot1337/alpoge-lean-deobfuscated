import RationalAbc.LocalEstimate.SectionPolynomials
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Reconstructing polynomial coordinates from regularity

Assume K is algebraically closed, as in the finite-point step of
P.M77634. Instead of clearing a common denominator and truncating,
we work in coordinates. A vector over the rational function field
has finite support in an extended basis, even if the original space
has infinite dimension. Regularity at every finite point forces each
reduced denominator to be one. The test at infinity bounds the degree
of each remaining polynomial.

This treats individual regular sections. The span over the function
field requires a further argument at the evaluation point.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

variable {K W ι : Type} [Field K] [AddCommGroup W] [Module K W]

-- New helper for the role of P.M77634 lines 132–144.
private theorem coefficient_eq (B : Module.Basis ι K W) (i : ι) (w : RatFunc K ⊗[K] W) :
    (B.baseChange (RatFunc K)).repr w i = extendFunctional (B.coord i) w := by
  induction w using TensorProduct.inductionOn with
  | add _ _ hu hv => simp [hu, hv]
  | tmul r x => rw [Module.Basis.baseChange_repr_tmul, extendFunctional_tmul]; rfl

private theorem polynomial_of_regular [IsAlgClosed K] (r : RatFunc K)
    (h : ∀ c : K, regularAt (c : OnePoint K) r) : r = embedPolynomial r.num := by
  have deg : r.denom.degree = 0 := by
    by_contra nonconstant
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root r.denom nonconstant
    exact h s hs
  have one := eq_one_of_monic_natDegree_zero r.monic_denom
    (natDegree_eq_of_degree_eq_some (n := 0) deg)
  have eq := r.num_div_denom
  rw [one, map_one, div_one] at eq
  exact eq.symm

-- Alternative to P.M77634 lines 51–67, 132–144 used at P.M76080 lines 97–106.
/-- For any nonzero polynomial q, regularity of (X^c / q) • w
at infinity gives the degree bound once deg q < c + e. -/
theorem polynomial_reconstruction [IsAlgClosed K] (w : RatFunc K ⊗[K] W)
    (regular : ∀ s : K, w ∈ regularVectors (s : OnePoint K) (⊤ : Submodule K W))
    {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ} (degree : (q.natDegree : ℤ) < c + e)
    (infty : ((RatFunc.X : RatFunc K) ^ c * (embedPolynomial q)⁻¹) • w ∈
      regularVectors OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, vectorPolynomial K e x = w := by
  classical
  let B := Module.Free.chooseBasis K W
  let D := B.baseChange (RatFunc K)
  let I := (D.repr w).support
  let f : ↥I → K[X] := fun i => (D.repr w i).num
  have poly (i : ↥I) : D.repr w i = embedPolynomial (f i) := by
    refine polynomial_of_regular _ fun s => ?_
    rw [show D = B.baseChange (RatFunc K) from rfl, coefficient_eq]
    exact regular_of_functional _ (regular s)
  have column_degree (i : ↥I) : (f i).degree < (e : WithBot ℕ) := by
    have nonzero : f i ≠ 0 := by
      intro h
      exact (Finsupp.mem_support_iff.1 i.property) ((poly i).trans (by rw [h, map_zero]))
    have test := regular_of_functional (B.coord i) infty
    rw [map_smul, ← coefficient_eq, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at test
    change regularAt OnePoint.infty (RatFunc.X ^ c * (D.repr w i / embedPolynomial q)) at test
    rw [poly i] at test
    have := (regular_at_infty_iff c nonzero hq).1 test
    exact (natDegree_lt_iff_degree_lt nonzero).1 (by omega)
  let t : Matrix (Fin e) ↥I K := fun r i => (f i).coeff r
  refine ⟨matrixAction W t (fun i => B i), ?_⟩
  rw [vectorPolynomial_matrix f t (fun _ _ => rfl) _ (fun i => .inl (column_degree i))]
  have expand : ∑ i ∈ I, D.repr w i • D i = w := D.linearCombination_repr w
  rw [← Finset.sum_coe_sort I] at expand
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) expand
  rw [poly i]
  change _ = embedPolynomial (f i) • (B.baseChange (RatFunc K)) i
  rw [Module.Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
