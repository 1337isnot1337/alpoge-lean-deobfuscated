/- Reading edition
Expands projective-line and affine-line sums over ZMod p, shows gradedJetSpace preserves
firstMoment, and over infinite K under integer-step hypotheses computes firstMoment for
truncated fibers, plane lines, P.jetFiberPlusScaledDual, and their (p + 1)-fold sum.
-/

module

public import P.PrimeCoordinates.P.PlaneCurveFiltrationData
import P.Auxiliary.O.OppositeFiltrationsAndStepDistances

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace BinaryProjectiveTriple
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem extend_apply_projective_embedding (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) :
    extendProjectiveFamily p y (embed2 p t) = y t :=
  congrArg y (Function.leftInverse_invFun (embed2 p).injective t)

theorem sum_prime_field_projective_embedding (g : OnePoint K → ℝ) : ∑ v ∈ primeFieldProjectivePoints p K, g v =
    ∑ t, g (embed2 p t) := Finset.sum_map ..

theorem sum_projectiveLine_eq (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g

theorem sum_const_projectiveLine (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_projectiveLine_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

theorem sum_affine_line_evaluations (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift : ∀ s b : ZMod p, ∑ a, g s (a + s * b) = ∑ a, g s a := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) (g s)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_comm (f := fun a (s : ZMod p) => g s (a + s * _)), shift,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, sum_projectiveLine_eq, mul_add]

variable [Infinite K]

theorem firstMoment_truncatedSupportFiber {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) (s : OnePoint K) :
    (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R s).firstMoment = ∑ t, (y t).firstMoment := by
  have hZCoordEq : ∀ v, (chartSupportData (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R).z v =
      extendProjectiveFamily p y ((primeFieldProjectivePoints p K).equivFin.symm v).1 := fun v =>
    (hy _).normalizeTrunc
  rw [truncatedSupportFiber, Data2.supportFiltration_degree_eq_sum _ (pointToModel_ne_zero s)]
  simp only [hZCoordEq]
  rw [(primeFieldProjectivePoints p K).equivFin.symm.sum_comp fun v => (extendProjectiveFamily p y v.1).firstMoment,
    Finset.sum_coe_sort _ fun v => (extendProjectiveFamily p y v).firstMoment, sum_prime_field_projective_embedding]
  simp only [extend_apply_projective_embedding]

omit [Infinite K] in
theorem firstMoment_gradedJetSpace (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
    (c : CellDecomposition M) (s : OnePoint K) :
    (b.gradedJetSpace g hg c).firstMoment = (b.eval2 (point2 s)).firstMoment := by
  simp only [Filtration2.firstMoment_eq_integral, SaturatedFiltration.gradedJetSpace, SaturatedFiltration.eval2,
      IsFiltration.toFiltration_step, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_gradedJetSpace hg,
    SaturatedFamily.dim_eval_eq_growthRate _ (pointToModel_ne_zero s)]

variable (P : ProjectivePlaneFiltrationData p M)

theorem firstMoment_column (j : OnePoint (ZMod p)) : (P.parallelLineFiber j).firstMoment = P.c.z.firstMoment + ∑ a, (P.z j a).firstMoment :=
  (firstMoment_truncatedSupportFiber (fun t => by cases t; exacts [P.c.int, P.int j _]) _).trans (sum_projectiveLine_eq _)

theorem firstMoment_line (a b : ZMod p) :
    (P.incidentLineFiber a b).firstMoment = (P.z OnePoint.infty b).firstMoment + ∑ s : ZMod p, (P.z s (a + s * b)).firstMoment :=
  (firstMoment_truncatedSupportFiber (fun t => by cases t <;> exact P.int _ _) _).trans (sum_projectiveLine_eq _)

theorem first_moment_H (j : OnePoint (ZMod p)) : (P.H j).firstMoment = P.c.z.firstMoment + ∑ a, (P.z j a).firstMoment :=
  (firstMoment_gradedJetSpace _ _ _ OnePoint.infty).trans (firstMoment_column P j)

theorem plane_first_moment_eq_sum (hH : ∀ j, IsIntegerStep (P.H j) ((p + 1) * P.c.R)) :
    P.jetFiberPlusScaledDual.firstMoment = P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment := by
  rw [ProjectivePlaneFiltrationData.jetFiberPlusScaledDual, Filtration2.firstMoment_box, firstMoment_truncatedSupportFiber hH,
      Filtration2.firstMoment_smul]
  simp only [first_moment_H, Finset.sum_add_distrib, sum_const_projectiveLine, NNReal.coe_natCast]
  linear_combination p * P.c.isOpposite.degree_add_eq_zero

theorem sum_line_first_moments : ∑ j, (P.parallelLineFiber j).firstMoment + ∑ a, ∑ b, (P.incidentLineFiber a b).firstMoment =
    (p + 1) * (P.c.z.firstMoment + ∑ j, ∑ a, (P.z j a).firstMoment) := by
  simp only [firstMoment_column, firstMoment_line]
  rw [sum_affine_line_evaluations fun j a => (P.z j a).firstMoment, Finset.sum_add_distrib, sum_const_projectiveLine]
  ring

end BinaryProjectiveTriple
end AuxiliaryTheory.PrimeCoordinates
