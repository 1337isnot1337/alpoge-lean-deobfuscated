/- Reading edition
Specializes the effective degree bounds for polynomial linear systems to a single
Ackermann-level bound ack 5 R, controlling kernel generators and low degree solutions.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.E.EffectiveLinearSyzygyDegreeBounds

set_option autoImplicit false
namespace PureShimuraBounds2.LinearSystem
open Matrix MvPolynomial
theorem linear_system_degree_bound_ack {k σ μ ν : Type} [Field k] [Fintype σ] [Fintype ν] {R b : ℕ} {M : Matrix μ ν (MvPolynomial σ k)} (l : 16 ≤ R)
    (h1 : Fintype.card σ ≤ R) (h2 : TaggedMatrixRank R M) (h3 : ∀ i j, (M i j).totalDegree ≤ R) (e : ack 5 R ≤ b) :
    (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span (MvPolynomial σ k) {y | M *ᵥ y = 0 ∧ ∀ j, (y j).totalDegree ≤ b}) ∧
    ∀ x d, (∀ i, ((M *ᵥ x) i).totalDegree ≤ d) → ∃ y, M *ᵥ y = M *ᵥ x ∧ ∀ j, (y j).totalDegree ≤ b * (d + 1) :=
  have o := (degreeBound_le_ack h1 le_rfl l).trans e
  (kernel_and_solution_degree_bounds h1 h2 h3).imp (fun h x z => Submodule.span_mono (fun _ y => And.intro y.1 fun j => (y.2 j).trans o) (h x z))
    fun h x d z => (h x d z).imp fun _ y => ⟨y.1, fun j => (y.2 j).trans (Nat.mul_le_mul_right _ o)⟩
theorem polynomial_matrix_degree_bounds : K.polynomialMatrixDegreeBounds := fun _ _ _ _ _ _ _ R M b h1 h2 h3 =>
  linear_system_degree_bound_ack (le_trans (by norm_num) b) h1 (rank_le_card_cols h2 M) h3 (ack_mono_left R (by norm_num : 5 ≤ 6))

end PureShimuraBounds2.LinearSystem
