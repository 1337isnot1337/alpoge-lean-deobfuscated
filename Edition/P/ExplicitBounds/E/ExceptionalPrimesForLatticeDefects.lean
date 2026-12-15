/- Reading edition
Combines degree bounds with logarithmically weighted prime sums to control accumulated
lattice expression defects outside an explicitly bounded set of primes.
-/

import P.ExplicitBounds.L.LatticeReductionEstimateStatements
import P.Auxiliary.M.MeasuredSublatticeVolumeAndShifts

namespace ArithBounds.LatticeReductionBounds
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm AuxiliaryTheory.CoordinateModels MetricCone ValuedLattice

theorem join_defect_degree_bounds : JoinDefectDegreeBounds := by
  intro A d U U' hU hU'
  have h := d.sup_left hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (ArithmeticModel.generated_sup hU hU')
  have hi := d.nonpos _ (ArithmeticModel.generated_inf hU hU')
  have h0 : 0 ≤ totalJoinDefect A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold totalJoinDefect at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem expression_degree_bound : ExpressionDegreeBound := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨hMem26, ha⟩ := hx
    refine ⟨hMem26, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨copyTailWeight, hDegY4⟩ := ih hx.1
    obtain ⟨wz, hWitnessSpec9⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := join_defect_degree_bounds A d _ _ copyTailWeight wz
    refine ⟨ArithmeticModel.generated_sup copyTailWeight wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((atomCount2 y + atomCount2 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨copyTailWeight, hDegY4⟩ := ih hx.1
    obtain ⟨wz, hWitnessSpec9⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := join_defect_degree_bounds A d _ _ copyTailWeight wz
    refine ⟨ArithmeticModel.generated_inf copyTailWeight wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((atomCount2 y + atomCount2 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le_log_prime (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem threshold_mul_log_two_le {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le_log_prime P) h.le hη.le (Real.log_natCast_nonneg _)

theorem finite_exceptional_prime_bound : FiniteExceptionalPrimeBound := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => threshold_mul_log_two_le hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem summable_exceptional_prime_bound : SummableExceptionalPrimeBound := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (threshold_mul_log_two_le hη P hP)
  obtain ⟨B, -, hB, hP⟩ := finite_exceptional_prime_bound hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P hPProp => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) hPProp) h⟩

private theorem exists_of_every_atom {α : Type} {q : α → Prop} : ∀ {x : LatticeExpression α}, x.everyAtom q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => exists_of_every_atom (x := x) h.1
  | .inf x _, h => exists_of_every_atom (x := x) h.1

private theorem combine_defect_exceptional_sets (A : ArithmeticModel) (d : DegreeTheory A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : LatticeExpression α)
    (hy : y.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((atomCount2 y + atomCount2 z : ℕ) : ℝ) ≤ N)
    (ihy : (atomCount2 y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((atomCount2 y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → expressionDefect A P f y ≤ ((atomCount2 y : ℝ) - 1) * η)
    (ihz : (atomCount2 z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((atomCount2 z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → expressionDefect A P f z ≤ ((atomCount2 z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((atomCount2 y + atomCount2 z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → expressionDefect A P f y + expressionDefect A P f z +
        A.localJoinDefect P (y.eval f) (z.eval f) ≤ (((atomCount2 y + atomCount2 z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ atomCount2 y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ atomCount2 z := Nat.cast_nonneg _
  obtain ⟨yWitness, hyAux, hy'⟩ := ihy (by linarith)
  obtain ⟨zWitness, hzAux, hz'⟩ := ihz (by linarith)
  obtain ⟨copyTailWeight, hDegY4⟩ := expression_degree_bound A d α f D y hy
  obtain ⟨wz, hWitnessSpec9⟩ := expression_degree_bound A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := join_defect_degree_bounds A d _ _ copyTailWeight wz
  have hMulLe := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨openWitness, hOpenAux, ho⟩ := summable_exceptional_prime_bound (fun P => A.localJoinDefect P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (LocalRelations.summable_log_mul_join_defect d copyTailWeight wz)
    (by unfold totalJoinDefect at hi; linarith) hη
  refine ⟨yWitness ∪ zWitness ∪ openWitness, ?_, fun P hP => ?_⟩
  · have hc : ((yWitness ∪ zWitness ∪ openWitness).card : ℝ) ≤ yWitness.card + zWitness.card + openWitness.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem expression_defect_bound_aux (A : ArithmeticModel) (d : DegreeTheory A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : LatticeExpression α)
    (hx : x.everyAtom (fun a => A.Generated (f a) ∧ -D ≤ d.deg (f a))) (hN : (atomCount2 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((atomCount2 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → expressionDefect A P f x ≤ ((atomCount2 x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [atomCount2], fun P _ => by simp [atomCount2, expressionDefect]⟩
  | sup y z ih ih' =>
    exact combine_defect_exceptional_sets A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact combine_defect_exceptional_sets A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem expression_defect_prime_bound : ExpressionDefectPrimeBound := by
  intro A d α f D η x hx hη
  obtain ⟨a, hMem26, ha⟩ := exists_of_every_atom hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ hMem26]
  obtain ⟨B, hB, hP⟩ :=
    expression_defect_bound_aux A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ atomCount2 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (atomCount2 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end ArithBounds.LatticeReductionBounds
