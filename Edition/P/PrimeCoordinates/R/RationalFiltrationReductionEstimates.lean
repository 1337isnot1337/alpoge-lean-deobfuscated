/- Reading edition
Defines bounded centered finite basic filtrations and combines discretization with degree
estimates to control errors in sums and distances after reduction at each prime.
-/

module

public import P.PrimeCoordinates.G.GaussianTruncationAndFiltrationBounds
public import P.AdditionalResults.N.NineModuleAggregateImport
import P.PrimeCoordinates.I.IndependentFiltrationsAndPolarCones
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {A : ArithmeticModel}

abbrev DegreeEstimates (d : DegreeTheory A) (C : ℝ) : Prop := d.DegreeEstimates C

structure IsRat (d : DegreeTheory A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.isFiniteBasic y
  mean : y.firstMoment = 0
  range : IsBoundedBy y R
  ht : d.D y ≤ B

theorem coneInput_isDense (A : ArithmeticModel) : A.toEquivariantModel.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall (A.dense ι), 2, by norm_num, by norm_num⟩
instance : A.toEquivariantModel.IsDense := coneInput_isDense A

theorem mass_sub_eq_one (A : ArithmeticModel) : mass2 (A.M.Sub Unit) = 1 := A.mass
theorem reduce_smul_action (P) (g : RenamingGroup) (y : A.M.F) : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := ArithmeticModel.reduce_action P g y
theorem reduce_firstMoment_and_norm (P) (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment ∧ norm2 (A.reduceFiltration P y) = norm2 y :=
  ⟨ArithmeticModel.degree_reduce P y, ArithmeticModel.norm_reduce P y⟩
theorem lipschitz_reduce (P) (y z : A.M.F) : dist (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ dist y z := by
  simpa using (ArithmeticModel.lipschitz_reduce P).dist_le_mul y z
theorem reduce_range_and_grid (P) {y : A.M.F} {δ R : ℝ} :
    (IsBoundedBy y R → IsBoundedBy (A.reduceFiltration P y) R) ∧ (IsDiscreteBounded y δ R → IsDiscreteBounded (A.reduceFiltration P y) δ R) :=
  map_preserves_bounds_and_grid _ (A.dim_red P) (A.reduction_top P)
theorem reduce_partitionElement (P) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) : A.reduceFiltration P (partitionValue A.toEquivariantModel Z) = partitionValue (A.res P) Z :=
  A.reduce_embed P (partitionPath_isAdapted h)
theorem reduce_indexElement (P) (I : Finset CoordSlot) : A.reduceFiltration P (indexElement A.toEquivariantModel I) = indexElement (A.res P) I :=
  A.reduce_embed P (negStep_top_adapted I)
theorem exists_support_of_finiteBasic {y : A.M.F} (h : A.isFiniteBasic y) : ∃ I, SupportedOn I y :=
  h.exists_on.imp fun I hI => supported_of_steps_in_approx_closure fun t => FiniteRankModel.generated_mem_closure (hI I subset_rfl t)
theorem polar_of_firstMoment_eq_zero {y : A.M.F} (h : y.firstMoment = 0) : InFixedPolar y := polar_of_mean_zero_of_dimensionProduct A.prod h

variable {d : DegreeTheory A} {C : ℝ}
private theorem degree_shift (y : A.M.F) (c : ℝ) : d.D (y.translate2 c) = d.D y := by simpa using d.D_smul_translate 1 c y
namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩
set_option linter.unusedVariables false
theorem zero_of_estimates (hA : DegreeEstimates d C) : IsRat d 0 0 0 :=
  ⟨.zero_filtration, Filtration2.first_moment_eq_zero2, ⟨Filtration2.step_const_of_le (by simp), fun _ => Filtration2.step_const_of_lt⟩, d.D_zero.le⟩
theorem g (hA : DegreeEstimates d C) (h : IsRat d y R B) (g : RenamingGroup) : IsRat d (g • y) R B :=
  ⟨h.fin.actOn g, (smul_preserves_law_moment g y).2.trans h.mean, (action_preserves_bounds_and_grid (δ := 0) g).1 h.range, (d.D_actOn g h.fin).trans_le h.ht⟩
theorem smul (hA : DegreeEstimates d C) (h : IsRat d y R B) (c : ℝ≥0) : IsRat d (c • y) (c * R) (c * B) :=
  ⟨h.fin.smul c, by rw [Filtration2.firstMoment_smul, h.mean, mul_zero], h.range.smul c, by
    rw [← degree_shift _ 0, d.D_smul_translate]
    exact mul_le_mul_of_nonneg_left h.ht c.2⟩
theorem centerByFirstMoment (hA : DegreeEstimates d C) (h : A.isFiniteBasic y) (hR : IsBoundedBy y R) : IsRat d y.centerByFirstMoment (R + |y.firstMoment|) (d.D y) :=
  ⟨h.translate2 _, Filtration2.firstMoment_centerByFirstMoment (mass_sub_eq_one A) y, abs_neg y.firstMoment ▸ hR.translate2 _, (degree_shift y _).le⟩
theorem truncate2 (hA : DegreeEstimates d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.truncate2 a).centerByFirstMoment (a + |(y.truncate2 a).firstMoment|) B :=
  (centerByFirstMoment hA (h.fin.truncate2 a) (isBoundedBy_truncate a y)).mono le_rfl ((d.D_truncate_le h.fin a).trans h.ht)
theorem discretize (hA : DegreeEstimates d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, A.isFiniteBasic w ∧ IsDiscreteBounded w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.firstMoment| ≤ 2 * δ := by
  obtain ⟨θ, ⟨hThetaPos, θ₁⟩, hD⟩ := d.exists_shift_discretize_degree_le h.fin hδ
  have step : ∀ a, ((y.discretize δ θ hδ).translate2 (-θ)).step a = y.step (θ + δ * ⌈a / δ⌉) := fun a => by simp
  have hDistShift : dist ((y.discretize δ θ hδ).translate2 (-θ)) y ≤ 2 * δ := by
    have shift := Filtration2.dist_translate_self (mass_sub_eq_one A) (y.discretize δ θ hδ) (-θ)
    have round := Filtration2.dist_discretize_le (θ := θ) hδ y
    rw [mass_sub_eq_one A, Real.sqrt_one, mul_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hThetaPos] at shift
    linarith [dist_triangle ((y.discretize δ θ hδ).translate2 (-θ)) (y.discretize δ θ hδ) y]
  refine ⟨_, (h.fin.discretize θ hδ).translate2 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩, ?_, hDistShift,
    (dist_center_le (mass_sub_eq_one A) _ h.mean).2.trans hDistShift⟩
  · rw [step, step, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (-R' / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    exact top_le_iff.1 (h.range.1.ge.trans ((y.anti (by linarith)).trans (step _).ge))
  · have := mul_le_mul_of_nonneg_left (Int.le_ceil (a / δ)) hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at this
    exact (step a).trans (h.range.2 _ (by linarith))
  · exact (degree_shift _ _).trans_le (hD.trans h.ht)
end IsRat
set_option linter.unusedVariables false in
theorem degree_eq_sum_step_indicators (hA : DegreeEstimates d C) {z : A.M.F} (h : A.isFiniteBasic z) {ϑ : ℝ} (hTheta13 : 0 < ϑ) {r : ℕ} (hz : IsDiscreteBounded z ϑ (r * ϑ)) :
    (∀ a, A.isFiniteBasic (Filtration2.indicator2 (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (Filtration2.indicator2 (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => .indicator2 (h.2 a), ?_⟩
  rw [DegreeTheory.D, GridBounded.integral_eq_sum hTheta13 hz d.deg d.deg_bot d.deg_top le_rfl, ← mul_neg, ← Finset.sum_neg_distrib]
  simp only [d.D_boolIndicator]
  refine congrArg _ (Finset.sum_bij (fun v _ => (v : ℕ) + 1 - (r : ℤ)) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) fun v _ => by push_cast; rfl)
  · rw [Finset.mem_Ioc]
    omega
  · exact Fin.ext (by omega)
  · rw [Finset.mem_Ioc] at hi
    exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp only; omega⟩

theorem exists_approximants_reduction_bounds (hA : DegreeEstimates d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B) (hz : IsRat d z R' B')
    (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) : ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.isFiniteBasic (y' ⊞₂ z') ∧ IsBoundedBy (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes, ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.reduceFiltration P y') (A.reduceFiltration P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', hYFin, my, hYDeg, ny, -⟩ := hy.discretize hA hδ le_rfl
  obtain ⟨z', hZFin, hZGrid, hZDeg, nz, -⟩ := hz.discretize hA hδ le_rfl
  have hYBounded : GridBounded y' δ S := ⟨my.1, my.2.mono hR⟩
  have hZBounded : GridBounded z' δ S := ⟨hZGrid.1, hZGrid.2.mono hR'⟩
  have hS : δ ≤ S := by linarith [hy.range.radius_nonneg2 (mass_sub_eq_one A)]
  have hSNonneg : 0 ≤ S := hδ.le.trans hS
  have box := hA.box y' z' δ S hδ hS hYFin hZFin hYBounded hZBounded
  have log : C * S * Real.log (2 * S / δ) ≤ C * S * (2 * S / δ) :=
    mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (mul_nonneg hA.nonneg hSNonneg)
  have part : ∀ T : Finset Nat.Primes, ∑ P ∈ T, A.localBoxDefect P y' z' * Real.log (P : ℕ) + d.D (y' ⊞₂ z') ≤
      B + B' + C * S * (2 * S / δ) := fun T => by
    have := (d.summable_log_mul_localBoxDefect hδ hYFin hZFin hYBounded hZBounded).sum_le_tsum T fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.localBoxDefect_nonneg ℓ y' z')
    simp only [DegreeTheory.boxDegreeDefect] at box
    simp only [mul_comm (A.localBoxDefect _ y' z')]
    linarith
  refine ⟨y', z', fun P => A.localBoxDefect P y' z', ny, nz, hYFin.box hZFin, (my.2.box hZGrid.2).mono (by linarith),
    by simpa using part ∅, fun P => ArithmeticModel.localBoxDefect_nonneg P y' z',
    fun T => by linarith [part T, d.D_nonneg (hYFin.box hZFin)], fun P => ?_⟩
  obtain ⟨gp, prod⟩ := d.reduce_dist_sq_and_inner_le hδ hYFin hZFin hYBounded hZBounded P
  refine ⟨gp, ?_⟩
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce]
  linarith

end AuxiliaryTheory.PrimeCoordinates
