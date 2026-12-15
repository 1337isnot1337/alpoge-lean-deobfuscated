/- Reading edition
Shows that frame matrices respect composition of field automorphisms up to sign when p ≥
1000 and the j-invariant differs from 0 and 1728.
-/

module
public import P.Consequences.F.FrickeValuesDetermineMatricesUpToSign
public import P.Consequences.F.FramePeriodLatticeHomothety
public import P.Consequences.F.FrameDeterminantIndependence

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem frame_mul_eq_up_to_sign (f : Frame W p L) (hj : jInv2 W ≠ 0) (hj' : jInv2 W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := frame_modular_j_ne_zero_and_1728 f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have hProdDetNeZero : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (frame_s_det_ne_zero f _ _) (frame_s_det_ne_zero f _ _)
  refine matrix_eq_up_to_sign_of_fricke_eq (by omega) hj0 hj1 (frame_s_det_ne_zero f _ _) hProdDetNeZero fun v _ => ?_
  have h1 := f.galoisEquivariant (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.galoisEquivariant t a 0 v, f.galoisEquivariant s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.compat12, f.compat12] at h2
  exact h2.symm

end ArithmeticResults.DegreeTheory
