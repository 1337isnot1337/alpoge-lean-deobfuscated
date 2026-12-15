/- Reading edition
Shows minuscule weights stay minuscule under reflection steps, so all coordinates stay
within absolute value one, yielding a finite invariant family and a defining matrix height
bound.
-/

import P.PureShimura.S.SemisimpleChevalleyGenerators
import P.PureShimura.C.CartanRelationsAndRaisingMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.M
open Matrix PureShimura2.Lie
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {ϖ m v : ι → ℤ}

theorem implicit_derivative_reflect (h : LocalChartData3 Aᵀ v) (i : ι) : LocalChartData3 Aᵀ (v - Pi.single i ((A *ᵥ v) i)) := by
  obtain ⟨j, m, o, rfl⟩ := h
  exact ⟨j, _, o.s m i, by rw [sub_sub, vecMul_transpose, mulVec_sub, mulVec_single_one]; rfl⟩
theorem dot_reflection_swap (v w : ι → ℤ) (i : ι) : v ⬝ᵥ (w - Pi.single i (w i) ᵥ* A) = (v - Pi.single i ((A *ᵥ v) i)) ⬝ᵥ w := by
  rw [dotProduct_sub, sub_dotProduct, dotProduct_comm v (_ ᵥ* A), ← dotProduct_mulVec, single_dotProduct, single_dotProduct,
    mul_comm]
theorem minuscule_sub_invariant (h : isMinuscule Aᵀ ϖ) (o : IsInvariantFamily A ϖ m) : isMinuscule Aᵀ (ϖ - m ᵥ* A) := by
  induction o with
  | z => rwa [zero_vecMul, sub_zero]
  | s m i _ ih => exact fun v k => by rw [add_vecMul, ← sub_sub, dot_reflection_swap]; exact ih _ (implicit_derivative_reflect k i)
theorem abs_coord_le_one (h : isMinuscule Aᵀ ϖ) (o : IsInvariantFamily A ϖ m) (i : ι) : |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have := minuscule_sub_invariant h o _ ⟨i, 0, .z, rfl⟩
  rwa [sub_zero, single_dotProduct, one_mul] at this
theorem exists_finite_invariant_family (d : A.det ≠ 0) (h : isMinuscule Aᵀ ϖ) : ∃ s : Finset (ι → ℤ), (∀ m, m ∈ s ↔ IsInvariantFamily A ϖ m) ∧
    (∀ m ∈ s, ∀ i, m + Pi.single i ((ϖ - m ᵥ* A) i) ∈ s) ∧ ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1 := by
  have f : {m | IsInvariantFamily A ϖ m}.Finite := ((Set.finite_Icc (-1 : ι → ℤ) 1).preimage (f := fun m => ϖ - m ᵥ* A) fun a _ b _ e =>
    sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).subset fun m o =>
      ⟨fun i => (abs_le.1 (abs_coord_le_one h o i)).1, fun i => (abs_le.1 (abs_coord_le_one h o i)).2⟩
  exact ⟨f.toFinset, fun _ => f.mem_toFinset, fun m o i => f.mem_toFinset.2 (IsInvariantFamily.s m i (f.mem_toFinset.1 o)),
    fun m o => abs_coord_le_one h (f.mem_toFinset.1 o)⟩

theorem defining_matrix_height_bound6 : DefiningMatrixHeightBound := fun 𝔤 _ _ _ _ H r b ϖ h => by
  have : IsAddTorsionFree 𝔤 := .of_isTorsionFree ℂ 𝔤
  have d : b.A.det ≠ 0 := nondegenerate_iff_det_ne_zero.1 b.nondegen
  obtain ⟨s, a, hsSpec, haSpec⟩ := exists_finite_invariant_family d h.2
  obtain ⟨ρ, p, q, -⟩ := IsTranslationBound.exists_matrix_rep (e := b.e) (f := b.f) ⟨fun i j => by rw [(b.sl2 j).lie_e_f, b.lie_h_e], fun i j => by
    rw [(b.sl2 j).lie_e_f, b.lie_h_f], b.lie_e_f_ne⟩ d b.A_diag_eq_two (fun i => (b.sl2 i).e_ne_zero)
    (raising_satisfies_relations b.A_diag_eq_two (cartanMatrix_symmetrizable_posDef b).1 hsSpec haSpec) raising_conjTranspose_eq_transpose fun x => ⟨x, b.span_ef.ge trivial, by rw [sub_self]; exact zero_mem _⟩
  exact ⟨s, ρ, a, p, fun i => ⟨(q i).1, by rw [(q i).1, (q i).2]⟩⟩
end PureShimura2.LT.M
