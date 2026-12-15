/- Reading edition
Shows adding vector fields or scaling preserves derivation lifts and pole conditions,
relates order shifts to multiplication by a differential, and characterizes pole
conditions via Riemann–Roch space membership.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] {X : Frame k F}

@[simp] theorem vectorField_apply (f h : F) : scaledDerivation2 X f h = f * X.D h := rfl

theorem lift_add_vectorField {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : ExtendsDerivation d a) (f : F) :
    ExtendsDerivation d (a + scaledDerivation2 X f) := fun c => by simp [ha c]

theorem good_approx_smul {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : ExtendsDerivation d a) (u : k) :
    ExtendsDerivation (u • d) (algebraMap k F u • a) := fun c => by
  rw [Derivation.smul_apply, ha c, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, map_mul]

theorem sum_single_apply2 {α : Type} (D : Finset α) (m : ℤ) (P : α) :
    (∑ x ∈ D, Finsupp.single x m) P = if P ∈ D then m else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

variable [IsCurveFunctionField k F]

theorem mem_graded_piece_iff_order_bounds (cl : FunctionFieldInputs) {n : ℤ} {E : Divisor2 k F} {q : F} :
    q ∈ X.R n E ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (-E P - n * X.K P) q := by
  rw [Frame.R, cl.spaceMono]
  refine forall_congr' fun P => ?_
  rw [show -((n • X.K + E) P) = -E P - n * X.K P by simp; ring]

theorem upper_tail_smul (cl : FunctionFieldInputs) {P : Place5 k F} {n : ℤ} {f : F} (c : k) (h : P.OrderAtLeast3 n f) : P.OrderAtLeast3 n (c • f) := by
  simpa [Algebra.smul_def] using P.bounded_mul67 cl.existence3 (P.ordGe_zero_algebraMap cl.valZero c) h

theorem DerivationLocalBound.add (cl : FunctionFieldInputs) {a a' : Derivation ℤ F F} {D : Finset (Place5 k F)} {z : Place5 k F → F} {N : ℕ}
    (h : DerivationLocalBound a D z N) (h' : DerivationLocalBound a' D z N) : DerivationLocalBound (a + a') D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, cl.dualSpan k F P _ _ _ (h.1 P hP).2 (h'.1 P hP).2⟩,
    fun P hP => cl.dualSpan k F P _ _ _ (h.2 P hP) (h'.2 P hP)⟩

theorem DerivationLocalBound.smul (cl : FunctionFieldInputs) {a : Derivation ℤ F F} {D : Finset (Place5 k F)} {z : Place5 k F → F} {N : ℕ}
    (h : DerivationLocalBound a D z N) (u : k) : DerivationLocalBound (algebraMap k F u • a) D z N :=
  ⟨fun P hP => ⟨(h.1 P hP).1, by simpa [Algebra.smul_def] using upper_tail_smul cl u (h.1 P hP).2⟩,
    fun P hP => by simpa [Algebra.smul_def] using upper_tail_smul cl u (h.2 P hP)⟩

theorem order_shift_mul_differential (co : LaurentExpansionAxioms) {P : Place5 k F} {z : F} (hz : P.order3 z = 1) (i : ℤ) (w : F) :
    P.OrderAtLeast3 (i + X.K P) w ↔ P.OrderAtLeast3 i (w * X.D z) := by
  simpa using (co k F X P z hz).2.2.2.2.2.2.2.2.1 (-1) i w

theorem pole_condition_iff_mem_riemannRoch (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) {D : Finset (Place5 k F)} {z : Place5 k F → F} {N : ℕ}
    (hz : ∀ P ∈ D, P.order3 (z P) = 1) (w : F) :
    DerivationLocalBound (scaledDerivation2 X w) D z N ↔ w ∈ X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)) := by
  rw [mem_graded_piece_iff_order_bounds cl]
  simp only [sum_single_apply2, DerivationLocalBound, vectorField_apply]
  refine ⟨fun h P => ?_, fun h => ⟨fun P hP => ⟨hz P hP, ?_⟩, fun P hP => ?_⟩⟩
  · split_ifs with hP
    · simpa using (order_shift_mul_differential co (hz P hP) _ w).2 (h.1 P hP).2
    · simpa using (order_shift_mul_differential co (P.order_uniformizer cl.valNeZero) _ w).2 (h.2 P hP)
  · exact (order_shift_mul_differential co (hz P hP) _ w).1 (by simpa [hP] using h P)
  · exact (order_shift_mul_differential co (P.order_uniformizer cl.valNeZero) _ w).1 (by simpa [hP] using h P)

end ArithmeticCore.ValuedFunctionFields.Conjugation
