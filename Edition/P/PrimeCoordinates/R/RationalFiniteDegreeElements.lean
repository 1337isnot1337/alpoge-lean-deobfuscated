/- Reading edition
Defines finite centered elements with bounded range and degree estimate, proves stability
under group action, scaling, truncation and centering, and combines approximations to
bound degrees of box sums.
-/

module
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.Analytic.N.NineModuleAggregateImport
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates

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
  mean : y.mean2 = 0
  range : IsBoundedBy y R
  ht : d.D y ≤ B

theorem coneInput_isDense (A : ArithmeticModel) : A.toEquivariantModel.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.toEquivariantModel.IsDense := coneInput_isDense A

theorem mass_sub_eq_one (A : ArithmeticModel) : mass2 (A.M.Sub Unit) = 1 := FiniteRankModel.lattice_unitDim_eq.trans A.mass

theorem reduce_smul_action (P) (g : RenamingGroup) (y : A.M.F) : A.restrictValue P (g • y) = g • A.restrictValue P y :=
  ArithmeticModel.reduce_action P g y

theorem degree_reduce (P) (y : A.M.F) : (A.restrictValue P y).mean2 = y.mean2 ∧ norm2 (A.restrictValue P y) = norm2 y :=
  ⟨ArithmeticModel.degree_reduce P y, ArithmeticModel.norm_reduce P y⟩

theorem lipschitz_reduce (P) (y z : A.M.F) : dist (A.restrictValue P y) (A.restrictValue P z) ≤ dist y z := by
  simpa using (ArithmeticModel.lipschitz_reduce P).dist_le_mul y z

theorem reduce_range_and_grid (P) {y : A.M.F} {δ R : ℝ} :
    (IsBoundedBy y R → IsBoundedBy (A.restrictValue P y) R) ∧ (IsDiscreteBounded y δ R → IsDiscreteBounded (A.restrictValue P y) δ R) :=
  map_preserves_bounds_and_grid (A.red P) (A.dim_red P) (A.reduction_top P)

theorem reduce_partitionElement (P) {Γ : Type} {Z : SampleDomain → Γ} (h : Loc Z) :
    A.restrictValue P (partitionValue A.toEquivariantModel Z) = partitionValue (A.res P) Z :=
  ArithmeticModel.reduce_F_of_admissible P (partitionPath_isAdapted h)

theorem reduce_indexElement (P) (I : Finset CoordSlot) : A.restrictValue P (indexElement A.toEquivariantModel I) = indexElement (A.res P) I :=
  ArithmeticModel.reduce_F_of_admissible P (negStep_top_adapted I)

theorem exists_support_of_finiteBasic {y : A.M.F} (h : A.isFiniteBasic y) : ∃ I, SupportedOn I y := by
  obtain ⟨I, hI⟩ := h.exists_on
  refine ⟨I, fun g I' hg hd => Filtration2.ext (funext fun a => ?_)⟩
  exact SubmoduleModel.Hom.app_eq_of_eq_on_generators _ (ψ := SubmoduleModel.Hom.id2 _)
    (fun U hU => move_supported_step_eq hg hd.symm hU) (hI I le_rfl a)

theorem polar_of_firstMoment_eq_zero {y : A.M.F} (h : y.mean2 = 0) : InFixedPolar y := fun p hp => by
  have e := Filtration2.inner_truncation (mass_sub_eq_one A) y p
  rw [A.truncation_eq_zero_of_invariant p hp, inner_zero_right2, h, zero_mul] at e
  linarith

variable {d : DegreeTheory A} {C : ℝ}
private theorem degree_shift (y : A.M.F) (c : ℝ) : d.D (y.translate2 c) = d.D y := by
  simpa using d.D_smul_translate 1 c y

private theorem abs_firstMoment_le_dist (w y : A.M.F) (hy : y.mean2 = 0) : |w.mean2| ≤ dist w y := by
  have e := Filtration2.dist_sq_eq_truncation_add_degree (mass_sub_eq_one A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.center2 y.center2)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem topPath (hA : DegreeEstimates d C) : IsRat d 0 0 0 := by
  have e := Filtration2.degree_smul 0 (0 : A.M.F)
  rw [MetricCone.zero_smul'] at e
  refine ⟨ArithmeticModel.isFiniteBasic.topPath, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.D_zero.le⟩ <;>
    simp [Filtration2.zero_step, *]

theorem g (hA : DegreeEstimates d C) (h : IsRat d y R B) (g : RenamingGroup) : IsRat d (g • y) R B :=
  ⟨h.fin.modularAction g, (A.toEquivariantModel.degree_actOn g y).trans h.mean,
    (action_preserves_bounds_and_grid (δ := 0) g).1 h.range, (d.D_modularAction g h.fin).trans_le h.ht⟩

theorem smul (hA : DegreeEstimates d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [Filtration2.degree_smul, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.D_smul_translate c 0 y).symm

theorem center2 (hA : DegreeEstimates d C) (h : A.isFiniteBasic y) (hR : IsBoundedBy y R) :
    IsRat d y.center2 (R + |y.mean2|) (d.D y) :=
  ⟨h.translate2 _, Filtration2.degree_truncation (mass_sub_eq_one A) y,
    by have e := hR.translate2 (-y.mean2); rwa [abs_neg] at e, (degree_shift y _).le⟩

theorem truncate2 (hA : DegreeEstimates d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.truncate2 a).center2 (a + |(y.truncate2 a).mean2|) B :=
  ⟨(h.fin.truncate2 a).translate2 _, Filtration2.degree_truncation (mass_sub_eq_one A) _,
    by have e := (isBoundedBy_truncate a y).translate2 (-(y.truncate2 a).mean2); rwa [abs_neg] at e,
    (degree_shift _ _).trans_le ((d.D_truncate_le h.fin a).trans h.ht)⟩

theorem discretize (hA : DegreeEstimates d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.isFiniteBasic w ∧ IsDiscreteBounded w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.mean2| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_dyadic_approx h.fin hδ
  have hm := mass_sub_eq_one A
  have st : ∀ a, ((y.discretize δ θ hδ).translate2 (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := Filtration2.dist_translate_self hm (y.discretize δ θ hδ) (-θ)
  have d₂ := Filtration2.dist_discretize_le (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have hDistTriangle := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.discretize θ hδ).translate2 _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (degree_shift _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (abs_firstMoment_le_dist _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem degree_eq_sum_step_indicators (hA : DegreeEstimates d C) {z : A.M.F} (h : A.isFiniteBasic z) {ϑ : ℝ} (hTheta13 : 0 < ϑ) {r : ℕ}
    (hz : IsDiscreteBounded z ϑ (r * ϑ)) :
    (∀ a, A.isFiniteBasic (Filtration2.indicator2 (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (Filtration2.indicator2 (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => ArithmeticModel.isFiniteBasic.indicator2 (h.2 a), ?_⟩
  simp only [DegreeTheory.D_boolIndicator, Finset.sum_neg_distrib, mul_neg]
  rw [DegreeTheory.D, (show GridBounded z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).integral_eq_sum hTheta13 d.deg d.deg_bot
    d.deg_top le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem exists_approximants_reduction_bounds (hA : DegreeEstimates d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.isFiniteBasic (y' ⊞₂ z') ∧
      IsBoundedBy (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.restrictValue P (y' ⊞₂ z')) (A.restrictValue P y' ⊞₂ A.restrictValue P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.restrictValue P y') (A.restrictValue P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', hyPrimeSpec, my, hyPrimeAux, hDistY, -⟩ := hy.discretize hA hδ le_rfl
  obtain ⟨z', hzPrimeSpec, mz, hzPrimeAux, hDistZ, -⟩ := hz.discretize hA hδ le_rfl
  have hGridBounded3 : GridBounded y' δ S := ⟨my.1, my.2.mono hR⟩
  have hZBounded : GridBounded z' δ S := ⟨mz.1, mz.2.mono hR'⟩
  have hyRangeSpec := hy.range.radius_nonneg2 (mass_sub_eq_one A)
  have box := hA.box y' z' δ S hδ (by linarith) hyPrimeSpec hzPrimeSpec hGridBounded3 hZBounded
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have hMulLogLe := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (ArithmeticModel.map_vector_nonneg ℓ y' z')
  have hT := fun T => (d.summable_log_mul_map_vector hδ hyPrimeSpec hzPrimeSpec hGridBounded3 hZBounded).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [DegreeTheory.boxDegreeDefect] at box
  refine ⟨y', z', fun P => A.mapVector P y' z', hDistY, hDistZ, hyPrimeSpec.box hzPrimeSpec, (my.2.box mz.2).mono (by linarith),
    by linarith, fun P => ArithmeticModel.map_vector_nonneg P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.mapVector _ y' z')]
    linarith [hT T, d.D_nonneg (hyPrimeSpec.box hzPrimeSpec)]
  · obtain ⟨h₁, h₂⟩ := d.reduce_dist_sq_and_inner_le hδ hyPrimeSpec hzPrimeSpec hGridBounded3 hZBounded P
    refine ⟨h₁, ?_⟩
    rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce]
    linarith

end AuxiliaryTheory.PrimeCoordinates
