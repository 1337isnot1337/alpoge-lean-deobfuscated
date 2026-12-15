/- Reading edition
Establishes generic fiber cardinality, expresses fiber sums through multiplication traces,
and derives the polynomial representation and basis change formula for fiber Gram
determinants.
-/

import P.GeometricBounds.L.LaurentPoleOrderToolkit
import P.GeometricBounds.F.FiberEvaluationMatricesAndDeterminants

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k : ℕ} {φ f : A} {b : Fin k → A}

theorem eventually_fiber_ncard_eq (hF : PlaneEquationFacts) (hA : HasGapCount A γ) (hk : 0 < k) (hφ : IsMonicPole k φ.1)
    (hf : IsMonicPole (k + 1) f.1) : ∀ᶠ T in cofinite, (periodPoints2 φ T).ncard = k := by
  obtain ⟨-, ⟨c, hc, -⟩, -, h⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨h₁, h₂⟩ := h 0 (c, 0) hc
  filter_upwards [h₁] with T hT
  obtain ⟨-, hd, hb⟩ := h₂ T
  rw [(hb hT).ncard_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    card_rootSet_eq_natDegree hT (IsAlgClosed.splits _), hd]

theorem eq_of_cofinite_eval_eq {P Q : ℂ[X]} (h : ∀ᶠ T in cofinite, P.eval T = Q.eval T) : P = Q :=
  eq_of_infinite_eval_eq P Q (infinite_of_finite_compl h)

theorem fiber_sum_eq_eval_trace2 (hk : 0 < k) {T : ℂ} (hT : (periodPoints2 φ T).ncard = k) {h : Fin k → A} (hg : traceGramDet φ h T ≠ 0) {y : A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ l, y * h l = ∑ l', aeval φ (N l l') * h l') :
    ∑ᶠ x ∈ periodPoints2 φ T, x y = N.trace.eval T := by
  obtain ⟨w, hw, hr⟩ := exists_injective_fiber_enumeration hk hT
  rw [fiber_gram_eq_eval_det_sq hw hr] at hg
  set H : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i a => w i (h a) with hH
  have hu : IsUnit H.det := ((pow_ne_zero_iff two_ne_zero).1 hg).isUnit
  have hmul : Matrix.diagonal (fun i => w i y) * H = H * (N.map (eval T)).transpose := by
    ext i l
    have e := congrArg (w i) (hN l)
    rw [map_mul, eval_polynomial_sum_on_fiber (hr ▸ mem_range_self i)] at e
    rw [Matrix.diagonal_mul, Matrix.mul_apply]
    exact e.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [← hr, finsum_mem_range hw, finsum_eq_sum_of_fintype, ← Matrix.trace_diagonal,
    ← Matrix.mul_nonsing_inv_cancel_right H (Matrix.diagonal _) hu, hmul, Matrix.trace_mul_comm,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu, Matrix.trace_transpose, Matrix.trace, Matrix.trace, eval_finsetSum]
  rfl

theorem gram_eq_det_sq_mul_of_basis_change {T : ℂ} (hT : (periodPoints2 φ T).Finite) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') : traceGramDet φ h T = M.det.eval T ^ 2 * traceGramDet φ b T := by
  have := hT.fintype
  let V : (Fin k → A) → Matrix (Fin k) (periodPoints2 φ T) ℂ := fun v => Matrix.of fun a x => x.1 (v a)
  have hV : ∀ v, traceGramDet φ v T = (V v * (V v).transpose).det := fun v => by
    refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
    rw [Matrix.of_apply, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Matrix.mul_apply]
    rfl
  have hh : V h = (evalRingHom T).mapMatrix M * V b := Matrix.ext fun a x => by
    rw [Matrix.mul_apply]
    exact (congrArg x.1 (hM a)).trans (eval_polynomial_sum_on_fiber x.2 _ _)
  rw [hV, hV, hh, Matrix.transpose_mul, Matrix.mul_assoc, Matrix.det_mul, ← Matrix.mul_assoc, Matrix.det_mul,
    Matrix.det_transpose, ← RingHom.map_det, coe_evalRingHom]
  ring

theorem IsPolyBasis.exists_gram_polynomial (hb : IsPolyBasis φ b) (hk : 0 < k) :
    ∃ G : ℂ[X], ∀ T, (periodPoints2 φ T).ncard = k → traceGramDet φ b T = G.eval T := by
  choose N hN using fun a a' => hb.exists_matrix_expansion fun l => b a * b a' * b l
  refine ⟨(Matrix.of fun a a' => (N a a').trace).det, fun T hT => ?_⟩
  rw [← coe_evalRingHom, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun a a' => ?_)
  simpa using fiber_sum_eq_eval_trace2 hk hT (hb.fiber_gram_ne_zero hk hT) (hN a a')

end ArithmeticCore.MilnorWood2.LaurentBasics
