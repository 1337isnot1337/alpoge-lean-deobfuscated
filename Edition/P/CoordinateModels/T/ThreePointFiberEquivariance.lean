/- Reading edition
Defines threePointLimit via supportFiberLimit on {0, 1, ∞} with values a, b, c. Proves s ↦
1 - s swaps a, b for finite s, LinearGroup equivariance via EquivariantGaussianEmbedding,
and under N.CancelsOnSteps on a, b, c both cancellation and shifting c by N.up.
-/

module

public import P.CoordinateModels.T.TransvectionsAndIntegerGradings

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (a b c : M.F)

theorem threePointFun_zero : threePointFun a b c (0 : PrimeFieldClosure p) = a := ite_eq_left rfl
theorem threePointFun_one : threePointFun a b c (1 : PrimeFieldClosure p) = b := by simp [threePointFun]
theorem threePointFun_infty : threePointFun a b c ∞ = c := by simp [threePointFun]
theorem forall_mem_threePoints_iff {P : OnePoint (PrimeFieldClosure p) → Prop} : (∀ v ∈ threePoints p, P v) ↔ P (0 : PrimeFieldClosure p) ∧ P (1 : PrimeFieldClosure p) ∧ P ∞ := by
  simp only [threePoints, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev threePointLimit (s : OnePoint (PrimeFieldClosure p)) : M.F := supportFiberLimit p (threePoints p) (threePointFun a b c) s

theorem threePointLimit_swap_one_sub (s : PrimeFieldClosure p) : threePointLimit b a c (1 - s : PrimeFieldClosure p) = threePointLimit a b c s := by
  classical
  let γ : GL (Fin 2) (PrimeFieldClosure p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : PrimeFieldClosure p, γ • (t : OnePoint (PrimeFieldClosure p)) = (1 - t : PrimeFieldClosure p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (1 : PrimeFieldClosure p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : PrimeFieldClosure p) : OnePoint (PrimeFieldClosure p)) = (0 : PrimeFieldClosure p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (PrimeFieldClosure p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (threePoints p).image (γ • ·) = threePoints p := by
    simp only [threePoints, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [threePointLimit, threePointLimit, ← supportFiberLimit_GL_invariant p _ (threePointFun a b c) s γ, nodes, fin]
  refine supportFiberLimit_congr p _ _ _ _ (forall_mem_threePoints_iff.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, threePointFun_zero, threePointFun_one]
  · rw [inv_smul_eq_iff.2 e₀.symm, threePointFun_zero, threePointFun_one]
  · rw [inv_smul_eq_iff.2 e.symm, threePointFun_infty, threePointFun_infty]

section Cancellation
variable {a b c} {N : GradingRep M} (ha : N.CancelsOnSteps a) (hb : N.CancelsOnSteps b) (hc : N.CancelsOnSteps c) (s : OnePoint (PrimeFieldClosure p))
include ha hb hc
private theorem threePointFun_cancels_on_threePoints : ∀ v ∈ threePoints p, N.CancelsOnSteps (threePointFun a b c v) :=
  forall_mem_threePoints_iff.2 ⟨by rwa [threePointFun_zero], by rwa [threePointFun_one], by rwa [threePointFun_infty]⟩
theorem threePointLimit_cancelsOnSteps : N.CancelsOnSteps (threePointLimit a b c s) := support_fiber_cancels_on_steps p _ _ s N.up_down_opposite (threePointFun_cancels_on_threePoints ha hb hc)
theorem threePointLimit_add_up_right : threePointLimit a b (c ⊞₂ N.up) s = threePointLimit a b c s ⊞₂ N.up := by
  classical
  have keep := support_fiber_add_smul p _ _ s N.up_down_opposite (threePointFun_cancels_on_threePoints ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [threePoints]), one_smul] at keep
  refine (supportFiberLimit_congr p _ _ _ _ (forall_mem_threePoints_iff.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [threePointFun_zero, threePointFun_zero, ite_eq_right (OnePoint.coe_ne_infty _), MetricCone.zero_smul2, box_zero]
  · rw [threePointFun_one, threePointFun_one, ite_eq_right (OnePoint.coe_ne_infty _), MetricCone.zero_smul2, box_zero]
  · rw [threePointFun_infty, threePointFun_infty, ite_eq_left rfl, one_smul]
end Cancellation

theorem smul_threePointLimit {m : ℕ} {κ : ℝ} (X : EquivariantGaussianEmbedding m M κ) (g : LinearGroup p m) (s : OnePoint (PrimeFieldClosure p)) :
    X.a g • threePointLimit a b c s = threePointLimit (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (supportFiberLimit_map p _ _ s (X.act.hom g) (X.act.preservesDimension g Unit)).symm.trans
    (supportFiberLimit_congr p _ _ _ _ (forall_mem_threePoints_iff.2 ⟨?_, ?_, ?_⟩))
  · rw [threePointFun_zero, threePointFun_zero]; rfl
  · rw [threePointFun_one, threePointFun_one]; rfl
  · rw [threePointFun_infty, threePointFun_infty]; rfl

end AuxiliaryTheory.CoordinateModels.TwistedBlockOrbits
