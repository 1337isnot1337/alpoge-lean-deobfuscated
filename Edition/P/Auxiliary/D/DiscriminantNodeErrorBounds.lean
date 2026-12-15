/- Reading edition
Combines degree and reduction distance estimates for generic fibers at coprime points to
bound the discriminant degree and the reduction error at each prime by a node error bound.
-/

module

public import P.Auxiliary.P.ProjectiveFiberStepDefectBounds
import P.Auxiliary.I.IntegralLatticeJetMatrices
import P.Auxiliary.L.LocalHeightsUnderMatrixOperations
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace PrimeDefects2
open MetricCone ArithmeticModel LocalModels
variable {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}

theorem fiber_D_eq_sum_neg_step_degree (hp : IsCoprime p.1 p.2) : d.D (E.supportFiltration.eval2 (intPairToRat p)) =
    ∑ j ∈ Finset.range (2 * E.degree2), -d.deg ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j)) := by
  have h0 := cast_coprime_pair_ne_zero ℚ hp
  rw [← d.adjustedD_triv, d.adjustedD_eq_neg_sum (y := E.supportFiltration.eval2 (intPairToRat p)) _ (finite_basic_h_fiber_of_ne_zero _ E.fin h0) (E.supportFiltration_eval_boundedBy h0),
    SupportReduction.sum_Ioc_eq_sum_fin E.degree2 fun a => d.adjustedDegree2 (LocalPointData.triv A) ((E.supportFiltration.eval2 (intPairToRat p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.adjustedDegree_triv]

theorem reduction_dist_sq_le_step_error_sum (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : IntegralChangeOfBasis E P) :
    dist (A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))) (E'.1.supportFiltration.eval2 (p.1, p.2)) ^ 2 ≤
      4 * E.degree2 * ∑ j ∈ Finset.range (2 * E.degree2),
        ValuedLattice.dist2 (A.red P ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j)))
          ((E'.1.supportFiltration.eval2 (p.1, p.2)).step (E.degree2 - j)) := by
  set x := A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))
  set y := E'.1.supportFiltration.eval2 (p.1, p.2)
  have hx : GridBounded x 1 E.degree2 := gridBounded_reduceFiltration P (grid_bounded_one_iff_integer_step.2 (E.supportFiltration_eval_boundedBy (cast_coprime_pair_ne_zero ℚ hp)))
  have hy : GridBounded y 1 E.degree2 := reduction_radius_eq E E' ▸ grid_bounded_one_iff_integer_step.2 (E'.1.supportFiltration_eval_boundedBy (cast_coprime_pair_ne_zero _ hp))
  have mean : x.mean2 = y.mean2 := by
    rw [ArithmeticModel.degree_reduce, E.supportFiltration_degree_eq_sum (p := intPairToRat p) (cast_coprime_pair_ne_zero ℚ hp),
      E'.1.supportFiltration_degree_eq_sum (cast_coprime_pair_ne_zero _ hp)]
    simp only [E'.2.2.1, ArithmeticModel.degree_reduce]
  have int := integral_eq_sum_ceil_grid one_pos (r := E.degree2) (f := fun a => ValuedLattice.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.bounded2.low a (by linarith), hy.bounded2.low a (by linarith), ValuedLattice.rel])
    (fun a ha => by
      simp [hx.bounded2.high a (by linarith), hy.bounded2.high a (by linarith), ValuedLattice.rel])
  have key := (Filtration2.dist_sq_and_norm_sq_sub_le hx.bounded2 hy.bounded2).1
  simp only [Filtration2.integral_abs_sub_of_degree_eq mean, int, one_mul, mul_one] at key
  rw [SupportReduction.sum_Ioc_eq_sum_fin E.degree2 fun a => ValuedLattice.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.degree2 * 2 = 4 * E.degree2 by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => ValuedLattice.rel_le_dist4 _ _) (by positivity))

theorem projective_bound_le_discr_factor {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.degree2 * importedProjectiveLevelBound d E C₀ p) ≤ d.nodeErrorBound C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.D_nonneg (E.fin v)
  have hh := ht_nonneg p
  have hR : 0 ≤ (E.degree2 : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.degree2 + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have hLogMono : Real.log (2 * E.H * E.degree2) ≤ Real.log (2 * E.H * (E.degree2 + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.degree2)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.degree2 : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [importedProjectiveLevelBound, base_proof, DegreeTheory.nodeErrorBound]
  nlinarith [mul_le_mul_of_nonneg_left hLogMono (by positivity : 0 ≤ C₀ * E.degree2 ^ 3 * (2 * E.degree2 + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem fiber_degree_and_reduction_error_bound {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (indicatorWeight : d.SectionDegreeAndDefectBound C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.supportFiltration.eval2 (intPairToRat p)) ≤ d.nodeErrorBound C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.nodeErrorBound C E p) ∧
      ∀ P (E' : Data2 (A.res P).M k), E.IsReduction P E' →
        dist (A.restrictValue P (E.supportFiltration.eval2 (intPairToRat p))) (E'.supportFiltration.eval2 (p.1, p.2)) ^ 2 ≤ 4 * E.degree2 * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.degree2 then (exists_eval_step_reduction_bound d E indicatorWeight hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.degree2), DefectWitness d ((E.supportFiltration.eval2 (intPairToRat p)).step (E.degree2 - j))
      (fun P (E' : IntegralChangeOfBasis E P) => (E'.1.supportFiltration.eval2 (p.1, p.2)).step (E.degree2 - j)) (ε j) (importedProjectiveLevelBound d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (exists_eval_step_reduction_bound d E indicatorWeight hp hj).choose_spec
  have total := projective_bound_le_discr_factor d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.degree2), importedProjectiveLevelBound d E C₀ p = 2 * E.degree2 * importedProjectiveLevelBound d E C₀ p := by simp
  have hD : d.D (E.supportFiltration.eval2 (intPairToRat p)) ≤ 2 * E.degree2 * importedProjectiveLevelBound d E C₀ p :=
    fiber_D_eq_sum_neg_step_degree d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).neg_deg_le
  have hDNonneg : 0 ≤ d.D (E.supportFiltration.eval2 (intPairToRat p)) := d.D_nonneg (finite_basic_h_fiber_of_ne_zero _ E.fin (cast_coprime_pair_ne_zero ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.degree2), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' hEMem => (reduction_dist_sq_le_step_error_sum E hp ⟨E', hEMem⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.degree2), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).val_sum_le_log_card s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).controlled_approx_of_same_point P ⟨E', hEMem⟩) (by positivity)

end PrimeDefects2
end AuxiliaryTheory
