/- Reading edition
Defines a function on the projective line taking prescribed values at zero, one and
infinity, and shows its limit interpolant is symmetric, preserves step cancellation and
commutes with group actions.
-/

module

public import P.CoordinateModels.C.CoordinateGradingsAndEquivariancePart2

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem projectiveTriple_zero : threePointFun a b c (0 : PrimeFieldClosure p) = a := by
  simp [threePointFun]
theorem projectiveTriple_one : threePointFun a b c (1 : PrimeFieldClosure p) = b := by
  simp [threePointFun]
theorem projectiveTriple_infty : threePointFun a b c ∞ = c := by
  simp [threePointFun]
theorem forall_mem_threePoints_iff {P : OnePoint (PrimeFieldClosure p) → Prop} : (∀ v ∈ threePoints p, P v) ↔
    P (0 : PrimeFieldClosure p) ∧ P (1 : PrimeFieldClosure p) ∧ P ∞ := by
  simp [threePoints]

abbrev threePointLimit (s : OnePoint (PrimeFieldClosure p)) : M.F := supportFiberLimit p (threePoints p) (threePointFun a b c) s

theorem threePointLimit_swap_one_sub (s : PrimeFieldClosure p) : threePointLimit b a c (1 - s : PrimeFieldClosure p) = threePointLimit a b c s := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : PrimeFieldClosure p, γ • (t : OnePoint (PrimeFieldClosure p)) = ((1 - t : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (threePoints p).image (γ • ·) = threePoints p := by
    simp [threePoints, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold threePointLimit
  rw [← supportFiberLimit_GL_invariant p (threePoints p) (threePointFun a b c) s γ, hN, hγ]
  refine supportFiberLimit_congr _ _ _ _ _ (forall_mem_threePoints_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), projectiveTriple_zero, projectiveTriple_one]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), projectiveTriple_zero, projectiveTriple_one]
  · rw [inv_smul_eq_iff.2 hi.symm, projectiveTriple_infty, projectiveTriple_infty]

section Setup3
variable {a b c} {N : GradingRep M} (ha : N.CancelsOnSteps a) (hb : N.CancelsOnSteps b) (hc : N.CancelsOnSteps c)
  (s : OnePoint (PrimeFieldClosure p))
include ha hb hc
private theorem threePointFun_cancels_on_threePoints : ∀ v ∈ threePoints p, N.CancelsOnSteps (threePointFun a b c v) := by
  exact forall_mem_threePoints_iff.2 ⟨by rwa [projectiveTriple_zero], by rwa [projectiveTriple_one], by rwa [projectiveTriple_infty]⟩
theorem threePointLimit_cancelsOnSteps : N.CancelsOnSteps (threePointLimit a b c s) := by
  exact support_fiber_cancels_on_steps p _ _ s N.of_equiv2 (threePointFun_cancels_on_threePoints ha hb hc)
theorem threePointLimit_add_up_right : threePointLimit a b (c ⊞₂ N.up) s = threePointLimit a b c s ⊞₂ N.up := by
  classical
  have key := support_fiber_add_smul p (threePoints p) (threePointFun a b c) s N.of_equiv2 (threePointFun_cancels_on_threePoints ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ threePoints p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [threePoints], one_smul] at key
  rw [← key]
  exact supportFiberLimit_congr _ _ _ _ _ (forall_mem_threePoints_iff.2 ⟨by simp [projectiveTriple_zero, MetricCone.zero_smul2],
    by simp [projectiveTriple_one, MetricCone.zero_smul2], by simp [projectiveTriple_infty]⟩)
end Setup3

theorem smul_threePointLimit {m : ℕ} {κ : ℝ} (X : TorusOrbits m M κ) (g : LinearGroup p m) (s : OnePoint (PrimeFieldClosure p)) :
    X.a g • threePointLimit a b c s = threePointLimit (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (supportFiberLimit_map p _ _ s (X.act.hom g) (X.act.size2 g Unit)).symm.trans
    (supportFiberLimit_congr _ _ _ _ _ fun v _ => ?_)
  unfold threePointFun
  split_ifs <;> rfl

end AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
