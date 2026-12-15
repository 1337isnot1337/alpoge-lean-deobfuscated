/- Reading edition
P.M26914 · How does a ring of integer matrices become a lattice with its adjoint map?

R is a ring with an injective ring homomorphism r to the integer n × n matrices. P is a real
positive definite matrix, and adj : R → R satisfies P r(adj a) = r(a)ᵀ P for every a. The theorem
(source lines 24–64) embeds R additively in the real n × n matrices, with their entries as
Euclidean coordinates, such that
  ⟨a, b⟩ = trace(r(a) r(adj b)).
It also gives the other properties of an AdjointEmbedding (P.M97936) with the given map adj.

1. The space (lines 7–22). On real matrices, ⟨A, B⟩ = trace(A Bᵀ) is the sum of the products of
   the entries. The Cauchy–Schwarz inequality for each entry of A B gives ‖A B‖ ≤ ‖A‖ ‖B‖.
2. The change of basis (lines 31–45). Write P = UᵀU with U invertible, and put V = U⁻¹ and
   ρ(a) = U r(a) V. This is multiplicative. The condition on adj becomes ρ(adj a) = ρ(a)ᵀ, so the
   given adjoint is now the transpose.
3. The inner product (lines 46–48). ⟨ρ(a), ρ(b)⟩ = trace(ρ(a) ρ(adj b)) = trace(U r(a adj b) V).
   The factors U and V cancel under the trace. So this number is the trace of an integer matrix,
   although ρ(a) itself has real entries.

Left multiplication by ρ(a) is the required linear map. Its adjoint is left multiplication by
ρ(a)ᵀ = ρ(adj a), and its norm is at most ‖ρ(a)‖ by step 1 (lines 55–63). The embedding is
injective because r is injective and U, V are invertible (line 64).

P.M49154 uses only step 1 of this module. It repeats the change of basis with two different
forms, one on each side. P.M97644 uses the theorem itself.
-/

import P.AdditionalResults.I.IntegralRingAndShortBasisStructures

namespace Independence4

open RealInnerProductSpace Matrix

private theorem exists_matrix_frobenius_isometry (n : Type) [Fintype n] : ∃ e : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n),
    (∀ A B, ⟪e A, e B⟫ = (A * Bᵀ).trace) ∧ ∀ A B, ‖e (A * B)‖ ≤ ‖e A‖ * ‖e B‖ := by
  let e : Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
    { toFun := fun A => WithLp.toLp 2 fun p => A p.1 p.2
      invFun := fun v => Matrix.of fun i j => v (i, j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he (A : Matrix n n ℝ) (p : n × n) : e A p = A p.1 p.2 := rfl
  refine ⟨e, fun A B => ?_, fun A B => ?_⟩
  · simp [PiLp.inner_apply, he, trace, mul_apply, Fintype.sum_prod_type, mul_comm]
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    simp only [EuclideanSpace.real_norm_sq_eq, he, Fintype.sum_prod_type, mul_apply]
    rw [Finset.sum_comm (f := fun i j => B i j ^ 2), Finset.sum_mul_sum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _

open scoped MatrixOrder in
theorem exists_adjoint_embedding2 {R n : Type} [Ring R] [Fintype n] [DecidableEq n] (r : R →+* Matrix n n ℤ)
    (hr : Function.Injective r) {P : Matrix n n ℝ} (hP : P.PosDef) (adj : R → R)
    (h : ∀ a, P * (r (adj a)).map ((↑) : ℤ → ℝ) = ((r a).map ((↑) : ℤ → ℝ))ᵀ * P) :
    ∃ F : AdjointEmbedding R (EuclideanSpace ℝ (n × n)), F.adjoint = adj ∧
      ∀ a b, ⟪F.embed a, F.embed b⟫ = (r a * r (adj b)).trace := by
  obtain ⟨e, inner, norm⟩ := exists_matrix_frobenius_isometry n
  obtain ⟨U, hU, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨V, hUV, hVU⟩ := isUnit_iff_exists.1 hU
  let c : Matrix n n ℤ →+* Matrix n n ℝ := (Int.castRingHom ℝ).mapMatrix
  replace h (a : R) : Uᵀ * U * c (r (adj a)) = (c (r a))ᵀ * (Uᵀ * U) := h a
  let ρ : R →+ Matrix n n ℝ := .mk' (fun a => U * c (r a) * V) fun a b => by simp only [map_add, mul_add, add_mul]
  have hρ (a : R) : ρ a = U * c (r a) * V := rfl
  have mul (a b : R) : ρ (a * b) = ρ a * ρ b := by
    simp only [hρ, map_mul, mul_assoc]
    rw [← mul_assoc V, hVU, one_mul]
  have star (a : R) : ρ (adj a) = (ρ a)ᵀ := by
    have : Vᵀ * (Uᵀ * U * c (r (adj a))) * V = Vᵀ * ((c (r a))ᵀ * (Uᵀ * U)) * V := by rw [h]
    simp only [mul_assoc, hUV, mul_one] at this
    rw [← mul_assoc Vᵀ Uᵀ, ← transpose_mul, hUV, transpose_one, one_mul] at this
    simp only [hρ, mul_assoc, this, transpose_mul]
  have value (a b : R) : ⟪e (ρ a), e (ρ b)⟫ = (r a * r (adj b)).trace := by
    rw [inner, ← star, ← mul, hρ, trace_mul_cycle, hVU, one_mul, map_mul]
    exact (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
  refine ⟨⟨e.toAddEquiv.toAddMonoidHom.comp ρ, .mk' (fun a => e.conj (LinearMap.mulLeft ℝ (ρ a))) fun a b => ?_, adj,
    fun a b => ?_, fun a u v => ?_, fun a b x => ?_, fun a v => ?_, fun a b => ⟨_, value a b⟩,
    e.injective.comp fun a b hab => hr (map_injective (Int.cast_injective (α := ℝ)) ?_)⟩, rfl, value⟩
  · ext1 v
    simp [add_mul]
  · simp [mul]
  · obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    simp only [AddMonoidHom.mk'_apply, LinearEquiv.conj_apply_apply, e.symm_apply_apply, LinearMap.mulLeft_apply, inner,
      star, transpose_mul, transpose_transpose]
    rw [mul_assoc, trace_mul_comm, mul_assoc]
  · change ⟪e (ρ (a * x)), e (ρ b)⟫ = ⟪e (ρ a), e (ρ (b * adj x))⟫
    simp only [inner, mul, star, transpose_mul, transpose_transpose, mul_assoc]
  · obtain ⟨v, rfl⟩ := e.surjective v
    simpa using norm (ρ a) v
  · exact hU.mul_left_cancel ((IsUnit.of_mul_eq_one U hVU).mul_right_cancel hab)

end Independence4
