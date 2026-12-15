/- Reading edition
Recovers coordinates in a linearly independent family using selected trace coefficients of
monomial products and a matrix of bounded scaled size.
-/

module
public import P.Arithmetic.B.BoundedInverseAndCommonDenominator
public import P.Arithmetic.E.EisensteinMonomialCoordinateInversion
import all P.Arithmetic.E.EisensteinMonomialCoordinateInversion

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain StatementData
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

theorem Frame.exists_bounded_trace_reconstruction {G : ℕ → ℕ} (hG : Good G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {J : ℝ} {η : Frame F K} {k m n D : ℕ} {u : Fin m → K} (hm : m ≤ G^[i] b)
    (hn : η.degree3 ≤ n) (hu : LinearIndependent F u) (hRegular62 : ∀ a, η.HasPoleBound2 D (η.triv k (u a)))
    (hSizeBound45 : ∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ j,
      (scaledHeightSize F J).size ((η.tracePoly (∏ a, η.triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
      (∀ a r, (scaledHeightSize F J).size (M a r) ≤ G^[i + 5] b) ∧
      ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.trivializedProductTraceCoeff k u (γ r) (I r) (∑ e, x e • u e) := by
  have hreg : ∀ a, η.IsIntegralOverParameter (η.triv k (u a)) := fun a => (hRegular62 a).1
  let A : Matrix (Frame.MonomialCoeffIndex m n D) (Fin m) F :=
    Matrix.of fun p a => η.trivializedProductTraceCoeff k u p.1.1 p.1.2 (u a)
  have hind : LinearIndependent F A.col :=
    Frame.linearIndependent_monomialCoeff_cols hn hRegular62 hu fun a => Submodule.subset_span ⟨a, rfl⟩
  have hA : ∀ p a, (scaledHeightSize F J).size (A p a) ≤ G^[i] b := by
    intro p a
    have h := hSizeBound45 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_pow_add_single] at h
  obtain ⟨I, M, hIndexProp, hM⟩ := exists_bounded_left_inverse hG hm hind hA
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.monomialCoeff_sum_smul hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [hIndexProp, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end ArithmeticCore.FrobeniusProjectiveFiltration
