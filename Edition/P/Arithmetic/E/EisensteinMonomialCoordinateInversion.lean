/- Reading edition
Provides a uniform constant so that coordinates of any combination of independent
bounded-pole elements are recovered by a bounded-height matrix applied to Eisenstein
monomial functionals, given height bounds on trace coefficients.
-/

module
public import P.Arithmetic.F.FrameMonomialCoefficientIndependence
public import P.Arithmetic.B.BoundedMinorInversesAndDenominators

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain StatementData
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem prod_pow_add_single {R : Type*} [CommMonoid R] {m : ℕ} (u : Fin m → R) (γ : Fin m → ℕ)
    (a : Fin m) : ∏ c, u c ^ ((γ + Pi.single a 1 : Fin m → ℕ) c) = u a * ∏ c, u c ^ γ c := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm (∏ c, u c ^ γ c)]
  simp [Pi.single_apply, pow_ite]

theorem exists_bounded_eisenstein_inversion (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (η : Frame F K) (k n D : ℕ) (b : Fin m → K)
      (H : ℝ), 0 ≤ H → η.degree3 ≤ n → LinearIndependent F b → (∀ a, η.HasPoleBound2 D (η.triv k (b a))) →
      (∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ i, ht ((η.tracePoly (∏ a, η.triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
        (∀ a r, ht (M a r) ≤ C * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.trivializedProductTraceCoeff k b (γ r) (i r) (∑ e, x e • b e) := by
  obtain ⟨C, hC, hCBound2⟩ := exists_minor_inverse_height_bound m
  refine ⟨C, hC, ?_⟩
  intro F K _ _ _ _ η k n D b H hH hn hb hBounded3 hHeight
  have hreg : ∀ a, η.IsIntegralOverParameter (η.triv k (b a)) := fun a => (hBounded3 a).1
  let A : Matrix (Frame.MonomialCoeffIndex m n D) (Fin m) F :=
    Matrix.of fun p a => η.trivializedProductTraceCoeff k b p.1.1 p.1.2 (b a)
  have hind : LinearIndependent F A.col :=
    Frame.linearIndependent_monomialCoeff_cols hn hBounded3 hb fun a => Submodule.subset_span ⟨a, rfl⟩
  have hHtLe4 : ∀ p a, ht (A p a) ≤ H := by
    intro p a
    have h := hHeight (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_pow_add_single] at h
  obtain ⟨I, M, hAddBound2, hM⟩ := hCBound2 F (Frame.MonomialCoeffIndex m n D) A H hH hind hHtLe4
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.monomialCoeff_sum_smul hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [hAddBound2, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end ArithmeticCore.FrobeniusProjectiveFiltration
