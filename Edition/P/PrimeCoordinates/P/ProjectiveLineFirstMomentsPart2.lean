/- Reading edition
Computes sums over projective lines of prime fields and the first moments of jets, line
families and lifted vectors. It concludes that line sums of first moments equal (p+1)
times the total moment.
-/

module
public import P.PrimeCoordinates.P.PlaneCurveHeightBoundData
import P.Auxiliary.O.OppositeFiltrationsAndCellSplits

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace GradedEstimates2
open MetricCone LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem extend_apply_projective_embedding (y : OnePoint (ZMod p) → M.F) (t : OnePoint (ZMod p)) : extendProjectiveFamily p y (embed2 p t) = y t :=
  congrArg y (Function.leftInverse_invFun (embed2 p).injective t)
theorem sum_prime_field_projective_embedding (g : OnePoint K → ℝ) : ∑ v ∈ primeFieldProjectivePoints p K, g v = ∑ t, g (embed2 p t) :=
  Finset.sum_map _ _ _
theorem sum_projectiveLine_eq (g : OnePoint (ZMod p) → ℝ) : ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a :=
  Fintype.sum_option g
theorem sum_const_projectiveLine (c : ℝ) : ∑ _ : OnePoint (ZMod p), c = (p + 1) * c := by
  rw [sum_projectiveLine_eq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]; ring
theorem sum_eq_card_mul_sum (g : OnePoint (ZMod p) → ZMod p → ℝ) :
    ∑ a, ∑ b, (g OnePoint.infty b + ∑ s : ZMod p, g s (a + s * b)) = p * ∑ j, ∑ a, g j a := by
  have shift (s b : ZMod p) : ∑ a, g s (a + s * b) = ∑ a, g s a :=
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have swap : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, g s (a + s * b) =
      ∑ b : ZMod p, ∑ s : ZMod p, ∑ a : ZMod p, g s (a + s * b) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Finset.sum_add_distrib, swap, shift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, sum_projectiveLine_eq (fun j => ∑ a, g j a)]
  ring

variable [Infinite K]
theorem firstMoment_truncatedSupportFiber {y : OnePoint (ZMod p) → M.F} {R : ℕ} (hy : ∀ t, IsIntegerStep (y t) R) (s : OnePoint K) :
    (truncatedSupportFiber (primeFieldProjectivePoints p K) (extendProjectiveFamily p y) R s).mean2 = ∑ t, (y t).mean2 := by
  delta truncatedSupportFiber
  rw [Data2.supportFiltration_degree_eq_sum _ (pointToModel_ne_zero s)]
  delta chartSupportData
  rw [Fintype.sum_equiv (primeFieldProjectivePoints p K).equivFin.symm _ (fun v => (normalizeTrunc R (extendProjectiveFamily p y v.1)).mean2)
      fun _ => rfl, Finset.sum_coe_sort (primeFieldProjectivePoints p K) fun v => (normalizeTrunc R (extendProjectiveFamily p y v)).mean2, sum_prime_field_projective_embedding]
  exact Finset.sum_congr rfl fun t _ => by rw [extend_apply_projective_embedding, (hy t).normalizeTrunc]
omit [Infinite K] in
theorem firstMoment_gradedJetSpace (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : CellDecomposition M) (s : OnePoint K) :
    (b.gradedJetSpace g hg c).mean2 = (b.eval2 (point2 s)).mean2 := by
  rw [Filtration2.firstMoment_eq_integral, Filtration2.firstMoment_eq_integral]
  congr 1 with a
  delta SaturatedFiltration.gradedJetSpace SaturatedFiltration.eval2
  simp only [IsFiltration.toFiltration_step, FiniteRankModel.val_eq_dim, SaturatedFamily.dim_eval_eq_growthRate _ (pointToModel_ne_zero s), SaturatedFamily.dim_gradedJetSpace hg]
variable (P : ProjectivePlaneFiltrationData p M)
theorem firstMoment_column (j : OnePoint (ZMod p)) : (P.parallelLineFiber j).mean2 = P.c.z.mean2 + ∑ a, (P.z j a).mean2 := by
  have hy (t : OnePoint (ZMod p)) : IsIntegerStep (t.elim P.c.z (P.z j)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.c.int | coe a => exact P.int j a
  exact (firstMoment_truncatedSupportFiber hy OnePoint.infty).trans (sum_projectiveLine_eq _)
theorem firstMoment_line (a b : ZMod p) :
    (P.incidentLineFiber a b).mean2 = (P.z OnePoint.infty b).mean2 + ∑ s : ZMod p, (P.z s (a + s * b)).mean2 := by
  have hy (t : OnePoint (ZMod p)) : IsIntegerStep (t.elim (P.z OnePoint.infty b) fun s => P.z s (a + s * b)) P.c.R := by
    induction t using OnePoint.rec with | infty => exact P.int _ b | coe s => exact P.int s _
  exact (firstMoment_truncatedSupportFiber hy OnePoint.infty).trans (sum_projectiveLine_eq _)
theorem first_moment_H (j : OnePoint (ZMod p)) : (P.H j).mean2 = P.c.z.mean2 + ∑ a, (P.z j a).mean2 :=
  (firstMoment_gradedJetSpace _ _ _ OnePoint.infty).trans (firstMoment_column P j)
theorem plane_first_moment_eq_sum (hH : ∀ j, IsIntegerStep (P.H j) ((p + 1) * P.c.R)) :
    P.weightedBoxSum.mean2 = P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2 := by
  delta ProjectivePlaneFiltrationData.weightedBoxSum
  rw [Filtration2.degree_box, Filtration2.degree_smul, firstMoment_truncatedSupportFiber hH, P.c.of_equiv2.mean2,
    Finset.sum_congr rfl fun j _ => first_moment_H P j, Finset.sum_add_distrib, sum_const_projectiveLine, NNReal.coe_natCast]
  ring
theorem sum_line_first_moments : ∑ j, (P.parallelLineFiber j).mean2 + ∑ a, ∑ b, (P.incidentLineFiber a b).mean2 =
    (p + 1) * (P.c.z.mean2 + ∑ j, ∑ a, (P.z j a).mean2) := by
  rw [Finset.sum_congr rfl fun j _ => firstMoment_column P j,
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => firstMoment_line P a b,
    sum_eq_card_mul_sum fun j a => (P.z j a).mean2, Finset.sum_add_distrib, sum_const_projectiveLine]
  ring

end GradedEstimates2
end AuxiliaryTheory.PrimeCoordinates
