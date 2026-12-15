/- Reading edition
Establishes additivity, identity, and order preservation for the induced real scaling
action on a splitting sublattice and constructs the corresponding order-automorphism shift
on its finite-distance sublattice.
-/

module
public import P.ZeroEstimates.D.DirectSplittingSupportedSublattices

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace SplittingSublattice
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} {actionData2 : ScalarInvariantTransfer T ω f} {B : DirectSplitting T ω f}
  {κ : Type} [Fintype κ]

theorem scale_add2 (s t : ℝ) {A : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ supportedSublattice actionData2 B κ) :
    tensorPowShift actionData2 (s + t) A = tensorPowShift actionData2 s (tensorPowShift actionData2 t A) := by
  apply (actionData2.J κ).injective
  rw [embed_scale_eq_tensorPow hA, embed_scale_eq_tensorPow (scale_mem_supportedSublattice hA t), embed_scale_eq_tensorPow hA, Closed2.shift_add5 _ _ hA.1]

theorem scale_zero3 {A : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ supportedSublattice actionData2 B κ) : tensorPowShift actionData2 0 A = A := by
  apply (actionData2.J κ).injective
  rw [embed_scale_eq_tensorPow hA, Closed2.shift_zero hA.1]

theorem scale_le_scale_iff (r : ℝ) {A A' : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ supportedSublattice actionData2 B κ) (hA' : A' ∈ supportedSublattice actionData2 B κ) :
    tensorPowShift actionData2 r A ≤ tensorPowShift actionData2 r A' ↔ A ≤ A' := by
  rw [← (actionData2.J κ).le_iff_le, embed_scale_eq_tensorPow hA, embed_scale_eq_tensorPow hA', Closed2.shift_le_shift_iff _ hA.1 hA'.1, (actionData2.J κ).le_iff_le]

theorem rel_u_tensorPow_ne_top (r : ℝ) : T.rel (B.u κ) (T.scale2 r (B.u κ)) ≠ ∞ := by
  rcases le_or_gt 0 r with hr | hr
  · rw [(B.pure κ).rel_tensor_self hr]
    exact ENNReal.ofReal_ne_top
  · have hle : B.u κ ≤ T.scale2 r (B.u κ) := by
      have e : B.u κ = T.scale2 (-r) (T.scale2 r (B.u κ)) := by
        rw [← Closed2.shift_add5 _ _ B.u_mem_class, neg_add_cancel, Closed2.shift_zero B.u_mem_class]
      calc B.u κ = T.scale2 (-r) (T.scale2 r (B.u κ)) := e
        _ ≤ T.scale2 r (B.u κ) := T.pow_le_pow_of_le (-r) (by linarith) _ (T.tensorPow_mem r _ B.u_mem_class)
    rw [T.rel_eq_zero_of_le hle]
    exact ENNReal.zero_ne_top

theorem scale_mem_finiteRelSublattice {A : actionData2.Q.toSubmoduleModel.Sub κ} (hA : A ∈ finiteRelSublattice actionData2 B κ) (r : ℝ) : tensorPowShift actionData2 r A ∈ finiteRelSublattice actionData2 B κ := by
  refine ⟨scale_mem_supportedSublattice hA.1 r, ?_⟩
  rw [embed_scale_eq_tensorPow hA.1]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨rel_u_tensorPow_ne_top r, ?_⟩)
    (T.rel_triangle _ (T.scale2 r (B.u κ)) _)
  rw [Closed2.rel_tensor_self r B.u_mem_class hA.1.1]
  exact hA.2

variable (actionData2 B) in
def shiftOrderIso (s : ℝ) (κ : Type) [Fintype κ] : finiteRelSublattice actionData2 B κ ≃o finiteRelSublattice actionData2 B κ where
  toFun A := ⟨tensorPowShift actionData2 (-s) A.1, scale_mem_finiteRelSublattice A.2 _⟩
  invFun A := ⟨tensorPowShift actionData2 s A.1, scale_mem_finiteRelSublattice A.2 _⟩
  left_inv A := Subtype.ext (by
    change tensorPowShift actionData2 s (tensorPowShift actionData2 (-s) A.1) = A.1
    rw [← scale_add2 _ _ A.2.1, add_neg_cancel, scale_zero3 A.2.1])
  right_inv A := Subtype.ext (by
    change tensorPowShift actionData2 (-s) (tensorPowShift actionData2 s A.1) = A.1
    rw [← scale_add2 _ _ A.2.1, neg_add_cancel, scale_zero3 A.2.1])
  map_rel_iff' {A A'} := by
    change tensorPowShift actionData2 (-s) A.1 ≤ tensorPowShift actionData2 (-s) A'.1 ↔ A.1 ≤ A'.1
    exact scale_le_scale_iff _ A.2.1 A'.2.1

theorem imageShift_val (s : ℝ) (A : finiteRelSublattice actionData2 B κ) : (shiftOrderIso actionData2 B s κ A).1 = tensorPowShift actionData2 (-s) A.1 := rfl

end SplittingSublattice

end ZeroEstimates.Field
