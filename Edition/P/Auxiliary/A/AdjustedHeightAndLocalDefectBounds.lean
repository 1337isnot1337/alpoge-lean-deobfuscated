/- Reading edition
Proves invariance, discretization and box-defect estimates for filtration degrees.
Expresses matrix volume via adjusted degrees and local defects. For nonzero u, bounds
the absolute valuation pairing by log |u| times the product of centered norms.
-/

module

public import P.Auxiliary.G.GridConvolutionPrimeCorrection
public import P.Auxiliary.R.RationalVolumeIdentitiesAndBounds
public import P.Auxiliary.A.AsymptoticHeightOfClosedSubsystems
import P.Auxiliary.L.LocalHeightsAndReductionOfBoxSums
import P.Auxiliary.G.GaussianTailEntropyEstimates
import P.Auxiliary.L.LogarithmicPrimeFactorization

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem integrable_deg_step (h : A.isFiniteBasic y) : Integrable fun a => d.deg (y.step a) :=
  Filtration2.integrable_step_of_finite_range h.1 d.deg d.deg_bot d.deg_top
theorem D_nonneg (h : A.isFiniteBasic y) : 0 ≤ d.D y :=
  neg_nonneg.2 (integral_nonpos fun a => d.nonpos _ (h.2 a))
theorem D_zero : d.D 0 = 0 := by
  simp only [D, Filtration2.zero_step, apply_ite d.deg, d.deg_top, d.deg_bot, ite_self, integral_zero, neg_zero]
theorem D_boolIndicator {S : A.M.Sub Unit} : d.D (Filtration2.indicator2 S) = -d.deg S := by
  have e : (fun a => d.deg ((Filtration2.indicator2 S).step a)) = (Set.Ioc 0 1).indicator fun _ => d.deg S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [Filtration2.step_indicator_of_nonpos S h₀, d.deg_top, Set.indicator_of_notMem fun h => h.1.not_ge h₀]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [Filtration2.step_indicator_of_pos_le_one S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [Filtration2.step_indicator_of_one_lt S h₁, d.deg_bot, Set.indicator_of_notMem fun h => h.2.not_gt h₁]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
theorem D_actOn (g : finiteRenamingGroup CoordSlot) (h : A.isFiniteBasic y) : d.D (A.toEquivariantModel.actOn g y) = d.D y := by
  simp only [D, EquivariantModel.actOn_step, d.act g _ (h.2 _)]
theorem D_smul_translate (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : d.D ((ξ • y).translate2 c) = ξ * d.D y := by
  have shift : d.D ((ξ • y).translate2 c) = d.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => d.deg ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul', d.D_zero, NNReal.coe_zero, zero_mul]
  · simp only [D, Filtration2.smul_step_of_ne_zero hξ]
    rw [Measure.integral_comp_div fun a => d.deg (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
theorem exists_shift_discretize_degree_le (h : A.isFiniteBasic y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, d.D (y.discretize δ θ hδ) ≤ d.D y := by
  simpa only [D, integral_neg] using Filtration2.exists_shift_integral_le h.1 hδ (fun S => -d.deg S) (by rw [d.deg_bot, neg_zero])
    (by rw [d.deg_top, neg_zero]) fun a => neg_nonneg.2 (d.nonpos _ (h.2 a))
theorem D_truncate_le (h : A.isFiniteBasic y) (a : ℝ≥0) : d.D (y.truncate2 a) ≤ d.D y := by
  refine neg_le_neg (integral_mono (d.integrable_deg_step h) (d.integrable_deg_step (h.truncate2 a)) fun b => ?_)
  simp only [Filtration2.step_truncate]
  split_ifs
  · exact (d.nonpos _ (h.2 b)).trans_eq d.deg_top.symm
  · exact le_rfl
  · exact (d.nonpos _ (h.2 b)).trans_eq d.deg_bot.symm
theorem eventually_discretizationBound : ∀ᶠ C in atTop, d.DiscretizationBound C := by
  filter_upwards [eventually_ge_atTop ((3 + 4 * √gaussianFourthMoment) * Real.pi)] with C hC x δ θ hδ a hx
  have fin : A.isFiniteBasic (((A.F x).discretize δ θ hδ).truncate2 a) := by
    refine ⟨Filtration2.discretize_truncate_finite_range _ θ hδ a, fun b => ?_⟩
    rw [Filtration2.step_truncate]
    split_ifs
    exacts [generated_top, generated_of_mem ⟨x, _, hx, rfl⟩, generated_bot]
  have hs : 0 < x.norm + δ := add_pos_of_nonneg_of_pos x.norm_nonneg2 hδ
  have bound : ∀ b, -d.deg ((((A.F x).discretize δ θ hδ).truncate2 a).step b) ≤
      (3 + 4 * √gaussianFourthMoment) * (1 + (b / (x.norm + δ)) ^ 2)⁻¹ := fun b => by
    rw [Filtration2.step_truncate]
    split_ifs
    · rw [d.deg_top, neg_zero]; positivity
    · refine (neg_le.1 (d.step _ ⟨x, _, hx, rfl⟩)).trans ?_
      rw [A.toEquivariantModel.val_step_embed hx]
      refine binEntropy_gaussianTail_le_profile x.norm_nonneg2 hδ (abs_le.2 ⟨?_, ?_⟩)
      · have := Int.le_ceil ((b - θ) / δ)
        rw [div_le_iff₀ hδ] at this
        linarith
      · have := Int.ceil_lt_add_one ((b - θ) / δ)
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at this
        linarith
    · rw [d.deg_bot, neg_zero]; positivity
  refine ⟨fin, ?_⟩
  have le := integral_mono (d.integrable_deg_step fin).neg ((integrable_inv_one_add_div_sq hs).const_mul _) bound
  rw [integral_const_mul, integral_inv_one_add_div_sq hs] at le
  rw [D, ← integral_neg, (A.toEquivariantModel.degree_norm_embed hx).2]
  exact le.trans (by nlinarith)
theorem eventually_boxDefectLowerBound : ∀ᶠ C in atTop, d.BoxDefectLowerBound C := by
  filter_upwards [eventually_ge_atTop 96] with C hC y z δ R hδ hR hyFin hzFin hy hz
  have h := d.integral_add_le_merge hδ hR hyFin hzFin hy hz d.deg d.deg_bot d.deg_top (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => by simpa using d.degree_defect_bound hS hS'
  have pos : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (hδ.le.trans hR) (Real.log_nonneg ((one_le_div hδ).2 (by linarith)))
  have := mul_le_mul_of_nonneg_right hC pos
  simp only [boxDegreeDefect, D]
  linarith

include d in
theorem local_b_add_sub_defect_le (hδ : 0 < δ) (hyFin : A.isFiniteBasic y) (hzFin : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (ℓ : Nat.Primes) (n : A.X ℓ) (hn : (A.pl ℓ).relativeVolume n = 0) :
    (A.pl ℓ).b y n + (A.pl ℓ).b z n - A.localBoxDefect ℓ y z ≤ (A.pl ℓ).b (y ⊞₂ z) n := by
  classical
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  have h := d.integral_add_le_merge hδ (le_max_right R δ) hyFin hzFin (hy.mono_radius (le_max_left R δ))
    (hz.mono_radius (le_max_left R δ)) (fun S => A.localHeight ℓ S n) (localHeight_bot ℓ n) (localHeight_top_of_volume_zero ℓ hn)
    (fun q => if q = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (fun q => ?_) 0 le_rfl fun S S' hS hS' => ?_
  · simp only [ite_mul, zero_mul, tsum_ite_eq] at h
    rw [b_eq_integral_localHeight ℓ hyFin.1 hn, b_eq_integral_localHeight ℓ hzFin.1 hn, b_eq_integral_localHeight ℓ (hyFin.box hzFin).1 hn]
    linarith
  · split_ifs with e
    · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
    · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))
  · simp only [ite_mul, zero_mul, tsum_ite_eq]
    linarith [localHeight_sup_inf_lower ℓ d hS hS' n]
include d in
theorem reduce_dist_sq_and_inner_le (hδ : 0 < δ) (hyFin : A.isFiniteBasic y) (hzFin : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R) (P : Nat.Primes) :
    dist (A.reduceFiltration P (y ⊞₂ z)) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P z) ^ 2 ≤ 8 * R * A.localBoxDefect P y z ∧
      pairing2 (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ pairing2 y z + 4 * R * A.localBoxDefect P y z := by
  have hR : 0 ≤ R := not_lt.1 fun hR => by
    have e := congrArg FiniteRankModel.relativeDimension (hy.2.1.symm.trans (hy.2.2 (-R) (by linarith)))
    rw [FiniteRankModel.dim_bot, ← FiniteRankModel.mass2, A.mass] at e
    exact one_ne_zero e
  obtain ⟨h₁, h₂⟩ := Filtration2.dist_sq_and_norm_sq_sub_le (gridBounded_reduceFiltration P (hy.box hδ hz)).bounded2
    ((gridBounded_reduceFiltration P hy).box hδ (gridBounded_reduceFiltration P hz)).bounded2
  have h₃ := mul_le_mul_of_nonneg_left (d.integral_abs_reduce_box_le hδ hyFin hzFin hy hz P) (by linarith : 0 ≤ 2 * (R + R))
  rw [norm_reduce, normOf_box_sq, normOf_box_sq, norm_reduce, norm_reduce] at h₂
  constructor <;> linarith

variable (ν : LocalPointData A) {S : A.M.Sub ι}
include d in
theorem localHeightDefect_nonneg (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (hS : A.Generated S) (n : A.X ℓ) :
    0 ≤ A.localHeightDefect ℓ t S n := by
  have pure := (A.pure2 ℓ (kernelOnSubspace t S)).1
  rw [lift_kernel] at pure
  have h := Closed2.heightAt_le_kernel_add t (A.pure2 ℓ S).1 pure (A.pure2 ℓ (ArithmeticModel.integerMatrixImage t S)).1 (A.map_placeImage_le ℓ t S)
    (extendedLocalDefect_ne_top ℓ (d.summable t S hS)) n.pt.2
  simp only [localHeightDefect, localDefect, localHeight, lift_kernel]
  linarith
theorem _root_.AuxiliaryTheory.ArithmeticModel.localHeightDefect_eq_zero_of_split [DecidableEq ι] (ℓ : Nat.Primes) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : s * t = 1) (S : A.M.Sub ι) (n : A.X ℓ) : A.localHeightDefect ℓ t S n = 0 := by
  rw [localHeightDefect, localDefect_eq_toReal, extendedLocalDefect_of_left_inverse ℓ h, kernel_eq_bot_of_left_inverse h, localHeight_bot, localHeight_map_of_left_inverse ℓ h]
  simp
theorem volume_eq_adjustedDegree_defects (t : Matrix κ ι ℤ) (hS : A.Generated S) :
    d.volume3 S t = d.adjustedSubspaceDegree ν S - d.adjustedSubspaceDegree ν (kernelOnSubspace t S) - d.adjustedSubspaceDegree ν (ArithmeticModel.integerMatrixImage t S) +
      (∑ ℓ ∈ ν.supp, Real.log ℓ * A.localHeightDefect ℓ t S (ν.n ℓ) +
        ∑' ℓ : {ℓ : Nat.Primes // ℓ ∉ ν.supp}, Real.log ℓ.1 * A.localDefect ℓ.1 t S) := by
  rw [volume3, ArithmeticModel.tau2, ← (summable_log_mul_localDefect (d.summable t S hS)).sum_add_tsum_subtype_compl ν.supp]
  simp only [adjustedSubspaceDegree, localHeightDefect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring
theorem adjustedDegree_add_defects_le_volume (t : Matrix κ ι ℤ) (hS : A.Generated S) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp) :
    d.adjustedSubspaceDegree ν S - d.adjustedSubspaceDegree ν (kernelOnSubspace t S) - d.adjustedSubspaceDegree ν (ArithmeticModel.integerMatrixImage t S) + ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ t S ≤
      d.volume3 S t := by
  classical
  have tau : ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ t S + ∑ ℓ ∈ ν.supp, Real.log ℓ * A.localDefect ℓ t S ≤ A.tau2 t S := by
    rw [← Finset.sum_union hs]
    exact (summable_log_mul_localDefect (d.summable t S hS)).sum_le_tsum _ fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hLogSumNonneg : 0 ≤ ∑ ℓ ∈ ν.supp, Real.log ℓ * A.localHeightDefect ℓ t S (ν.n ℓ) :=
    Finset.sum_nonneg fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (d.localHeightDefect_nonneg ℓ t hS _)
  simp only [localHeightDefect, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hLogSumNonneg
  simp only [volume3, adjustedSubspaceDegree]
  linarith
theorem adjustedDegree_triv (S : A.M.Sub ι) : d.adjustedSubspaceDegree (LocalPointData.triv A) S = d.deg S := by simp [adjustedSubspaceDegree, LocalPointData.triv]
theorem adjustedD_triv (y : A.M.F) : d.adjustedFiltrationDegree (LocalPointData.triv A) y = d.D y := by simp [adjustedFiltrationDegree, LocalPointData.triv]
theorem adjustedDegree_bot : d.adjustedSubspaceDegree ν (⊥ : A.M.Sub ι) = 0 := by simp [adjustedSubspaceDegree, d.deg_bot, localHeight_bot]
theorem adjustedDegree_top : d.adjustedSubspaceDegree ν (⊤ : A.M.Sub ι) = 0 := by simp [adjustedSubspaceDegree, d.deg_top, localHeight_top_of_volume_zero _ (ν.relativeVolume_eq_zero _)]
theorem volume_eq_sub_of_split [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (hS : A.Generated S) :
    d.volume3 S t = d.adjustedSubspaceDegree ν S - d.adjustedSubspaceDegree ν (ArithmeticModel.integerMatrixImage t S) := by
  rw [d.volume_eq_adjustedDegree_defects ν t hS, kernel_eq_bot_of_left_inverse h, d.adjustedDegree_bot]
  simp [localHeightDefect_eq_zero_of_split _ h, localDefect_eq_toReal, extendedLocalDefect_of_left_inverse _ h]
theorem adjustedDegree_blockSum {S' : A.M.Sub κ} (hS : A.Generated S) (hS' : A.Generated S') :
    d.adjustedSubspaceDegree ν (blockSum2 S S') = d.adjustedSubspaceDegree ν S + d.adjustedSubspaceDegree ν S' := by
  simp only [adjustedSubspaceDegree, d.blockSum S S' hS hS', localHeight_directSum, mul_add, Finset.sum_add_distrib]
  ring
theorem adjustedDegree_sigmaTensor {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) :
    d.adjustedSubspaceDegree ν (LocalModels.productSub U) = ∑ j, d.adjustedSubspaceDegree ν (U j) := by
  simp only [adjustedSubspaceDegree, d.deg_productSub h, localHeight_productSub, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
theorem adjustedD_eq_neg_integral (h : A.isFiniteBasic y) : d.adjustedFiltrationDegree ν y = -∫ a, d.adjustedSubspaceDegree ν (y.step a) := by
  have int : ∀ ℓ : Nat.Primes, Integrable fun a => Real.log ℓ * A.localHeight ℓ (y.step a) (ν.n ℓ) := fun ℓ =>
    (Filtration2.integrable_step_of_finite_range h.1 (fun S => A.localHeight ℓ S (ν.n ℓ)) (localHeight_bot ℓ _) (localHeight_top_of_volume_zero ℓ (ν.relativeVolume_eq_zero ℓ))).const_mul _
  simp only [adjustedFiltrationDegree, D, adjustedSubspaceDegree, b_eq_integral_localHeight _ h.1 (ν.relativeVolume_eq_zero _)]
  rw [integral_add (d.integrable_deg_step h) (integrable_finsetSum _ fun ℓ _ => int ℓ),
    integral_finsetSum _ fun ℓ _ => int ℓ]
  simp only [integral_const_mul]
  ring
theorem adjustedD_eq_neg_sum (h : A.isFiniteBasic y) {R : ℕ} (hy : LocalModels.IsIntegerStep y R) :
    d.adjustedFiltrationDegree ν y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, d.adjustedSubspaceDegree ν (y.step i) := by
  rw [d.adjustedD_eq_neg_integral ν h, (grid_bounded_one_iff_integer_step.2 hy).integral_eq_sum one_pos (d.adjustedSubspaceDegree ν) (d.adjustedDegree_bot ν)
    (d.adjustedDegree_top ν) (mul_one _).ge]
  simp
theorem _root_.AuxiliaryTheory.ArithmeticModel.local_b_eq_sum_height (ℓ : Nat.Primes) {R : ℕ} (hy : LocalModels.IsIntegerStep y R) (n : A.X ℓ)
    (hn : (A.pl ℓ).relativeVolume n = 0) : (A.pl ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.localHeight ℓ (y.step i) n := by
  have hy' := grid_bounded_one_iff_integer_step.2 hy
  rw [b_eq_integral_localHeight ℓ (hy'.finite_range2 one_pos) hn,
    hy'.integral_eq_sum one_pos (fun S => A.localHeight ℓ S n) (localHeight_bot ℓ n) (localHeight_top_of_volume_zero ℓ hn) (mul_one _).ge]
  simp
theorem adjustedD_boxplus_le {C : ℝ} (hC : d.BoxDefectLowerBound C) (hδ : 0 < δ) (hR : δ ≤ R) (hyFin : A.isFiniteBasic y) (hzFin : A.isFiniteBasic z)
    (hy : GridBounded y δ R) (hz : GridBounded z δ R) :
    d.adjustedFiltrationDegree ν (y ⊞₂ z) ≤ d.adjustedFiltrationDegree ν y + d.adjustedFiltrationDegree ν z + C * R * Real.log (2 * R / δ) := by
  have box := hC y z δ R hδ hR hyFin hzFin hy hz
  have part := (d.summable_log_mul_localBoxDefect hδ hyFin hzFin hy hz).sum_le_tsum ν.supp fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (localBoxDefect_nonneg ℓ y z)
  have col := Finset.sum_le_sum fun ℓ (_ : ℓ ∈ ν.supp) => mul_le_mul_of_nonneg_left
    (d.local_b_add_sub_defect_le hδ hyFin hzFin hy hz ℓ (ν.n ℓ) (ν.relativeVolume_eq_zero ℓ)) (Real.log_natCast_nonneg ℓ)
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at col
  simp only [boxDegreeDefect] at box
  simp only [adjustedFiltrationDegree]
  linarith
theorem _root_.AuxiliaryTheory.ArithmeticModel.valuationPairing_eq_finite_sum {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) (s : Finset Nat.Primes)
    (hs : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u → ℓ ∈ s) : A.globalValuationPairing u y z = ∑ ℓ ∈ s, A.localValuationPairing ℓ u y z := by
  refine finsum_eq_sum_of_support_subset _ fun ℓ hℓ => hs ℓ (by_contra fun h => hℓ ?_)
  change A.localValuationPairing ℓ u y z = 0
  rw [localValuationPairing, padicValInt.eq_zero_of_not_dvd h, Nat.cast_zero, ((A.pl ℓ).centeredLift_bounds z z).2.2.2.1, FiltrationPlace.busemann_origin, mul_zero]
theorem _root_.AuxiliaryTheory.ArithmeticModel.abs_valuationPairing_le {u : ℤ} (hu : u ≠ 0) (y z : A.M.F) :
    |A.globalValuationPairing u y z| ≤ Real.log |(u : ℝ)| * (norm2 z.centerByFirstMoment * norm2 y.centerByFirstMoment) := by
  have fin : {ℓ : Nat.Primes | ((ℓ : ℕ) : ℤ) ∣ u}.Finite :=
    ((Set.finite_Iic u.natAbs).preimage Subtype.val_injective.injOn).subset fun ℓ hℓ =>
      Nat.le_of_dvd (Int.natAbs_pos.2 hu) (Int.natCast_dvd.1 hℓ)
  have one : ∀ ℓ : Nat.Primes, |A.localValuationPairing ℓ u y z| ≤
      Real.log ℓ * padicValInt ℓ u * (norm2 z.centerByFirstMoment * norm2 y.centerByFirstMoment) := fun ℓ => by
    obtain ⟨-, -, hPlaceSelf, base, -⟩ := (A.pl ℓ).centeredLift_bounds z z
    have h := (A.pl ℓ).abs_busemann_le y ((A.pl ℓ).centeredLift ((padicValInt ℓ u : ℝ≥0) • z))
    rw [← base, hPlaceSelf (padicValInt ℓ u) 0, NNReal.coe_zero, sub_zero, NNReal.abs_eq, NNReal.coe_natCast] at h
    rw [localValuationPairing, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans_eq (by ring)) (Real.log_natCast_nonneg _)
  rw [valuationPairing_eq_finite_sum hu y z fin.toFinset fun ℓ h => fin.mem_toFinset.2 h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun ℓ _ => one ℓ).trans ?_)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (normOf_nonneg _) (normOf_nonneg _))
  exact sum_le_hasSum _ (fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (hasSum_log_mul_padicValInt u)

end DegreeTheory
end AuxiliaryTheory
