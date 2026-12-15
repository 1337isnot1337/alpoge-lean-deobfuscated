/- Reading edition
Defines little-o closeness of prime-indexed reductions, proves it is an equivalence
compatible with box, scaling and group action, and shows scaled norms, distances and Gram
pairings converge to cone values.
-/

module

public import P.Auxiliary.H.HeightFunctionalBasicProperties
public import P.Auxiliary.G.GluedFiberChartPropertiesPart2
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
abbrev PrimeFiltrationFamily := ∀ p : ℕ × Nat.Primes, (S.A.res p.2).M.F
def ControlledApprox (w w' : S.PrimeFiltrationFamily) : Prop := (fun p => dist (w p) (w' p)) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ)
variable {S} {x z : S.X} {w w' w'' : S.PrimeFiltrationFamily}

private theorem const_is_little_o_scale (c : ℝ) : (fun _ => c) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) := by
  exact isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp
    ((FiltrationApproximation.tendsto_lambda_atTop S).comp R.tendsto_fst_primesFilter)))
private theorem controlled_approx_of_dist_le {e : ℕ × Nat.Primes → ℝ} (he : e =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ᶠ p in R.indexedPrimeFilter, dist (w p) (w' p) ≤ e p) : S.ControlledApprox w w' := by
  refine (IsBigO.of_bound' (h.mono fun p hp => ?_)).trans_isLittleO he
  rw [Real.norm_of_nonneg dist_nonneg]
  exact hp.trans (Real.le_norm_self _)
private theorem tendsto_div_of_little_o_error {a b e : ℕ × Nat.Primes → ℝ} {c : ℝ}
    (he : e =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ))
    (h : ∀ p, |a p - b p| ≤ e p) (ha : Tendsto (fun p => a p / S.lam p.1) R.indexedPrimeFilter (𝓝 c)) :
    Tendsto (fun p => b p / S.lam p.1) R.indexedPrimeFilter (𝓝 c) := by
  have hd : (fun p => a p - b p) =o[R.indexedPrimeFilter] fun p => (S.lam p.1 : ℝ) :=
    (IsBigO.of_bound' (.of_forall fun p => (h p).trans (Real.le_norm_self _))).trans_isLittleO he
  simpa [sub_div] using ha.sub hd.tendsto_div_nhds_zero
theorem ControlledApprox.symm (h : S.ControlledApprox w w') : S.ControlledApprox w' w := by
  unfold ControlledApprox at *
  simpa only [dist_comm] using h
theorem ControlledApprox.trans (h : S.ControlledApprox w w') (h' : S.ControlledApprox w' w'') : S.ControlledApprox w w'' := by
  exact controlled_approx_of_dist_le (IsLittleO.add h h') (.of_forall fun p => dist_triangle _ _ _)
theorem controlled_approx_of_eventually_eq (h : ∀ᶠ p in R.indexedPrimeFilter, w p = w' p) : S.ControlledApprox w w' := by
  exact controlled_approx_of_dist_le (const_is_little_o_scale 0) (h.mono fun p hp => by simp [hp])
theorem reduction_rep_of_representative {y} (h : S.DegreeCompatible y x.1) : S.IntegralChangeOfBasis x fun p => S.A.restrictValue p.2 (y p.1) := by
  exact ⟨y, h, (const_is_little_o_scale 0).congr_left fun p => (dist_self _).symm⟩
theorem IntegralChangeOfBasis.controlled_approx_of_same_point (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis x w') : S.ControlledApprox w w' := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y₀, h₀, hn'⟩ := h'
  have lim : Tendsto (fun i => dist (y i) (y₀ i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
    simpa only [dist_self] using DegreeCompatible.tendsto_dist_ultraproduct hy h₀
  refine ControlledApprox.trans (ControlledApprox.symm (w := fun p => S.A.restrictValue p.2 (y p.1)) hn) (ControlledApprox.trans (controlled_approx_of_dist_le
    ((FiltrationApproximation.isLittleO_lambda_of_div_tendsto S lim).comp_tendsto R.tendsto_fst_primesFilter) (.of_forall fun p => ?_)) hn')
  simpa using (ArithmeticModel.lipschitz_reduce p.2).dist_le_mul (y p.1) (y₀ p.1)
theorem IntegralChangeOfBasis.congr (h : S.IntegralChangeOfBasis x w) (e : S.ControlledApprox w w') : S.IntegralChangeOfBasis x w' := by
  obtain ⟨y, hy, hn⟩ := h
  exact ⟨y, hy, ControlledApprox.trans (w := fun p => S.A.restrictValue p.2 (y p.1)) hn e⟩
theorem eventually_reduction_box_error_le {y y' : ℕ → S.A.M.F} {ρ : ℕ → ℕ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧ S.A.isFiniteBasic (y' i) ∧ LocalModels.IsIntegerStep (y i) (ρ i) ∧
      LocalModels.IsIntegerStep (y' i) (ρ i) ∧
      1 ≤ ρ i ∧ (ρ i : ℝ) ≤ R.J i ∧ S.d.D (y i) ≤ R.J i ^ 3 ∧ S.d.D (y' i) ≤ R.J i ^ 3) :
    ∀ᶠ p in R.indexedPrimeFilter, S.A.mapVector p.2 (y p.1) (y' p.1) ≤ 1 / R.J p.1 ^ 2 ∧
      dist (S.A.restrictValue p.2 (y p.1 ⊞₂ y' p.1))
        (S.A.restrictValue p.2 (y p.1) ⊞₂ S.A.restrictValue p.2 (y' p.1)) ≤ 1 := by
  have hc := S.hA.nonneg
  have hEventually11 := (GrowthScale.tendsto_scale_atTop (R := R)).eventually_ge_atTop (8 + 2 * S.c₀)
  refine ((R.eventually_primes_le_inv_sq _ (.of_forall fun i P => ArithmeticModel.map_vector_nonneg P (y i) (y' i))
    ((h.and hEventually11).mono fun i ⟨⟨compatibility_of_successive_data, hyPrimeBasic, hy, hy', h1, hρ, hD, hD'⟩, hIndexJ⟩ s => ?_)).and
    (R.tendsto_fst_primesFilter.eventually (h.and hEventually11))).mono
      fun p ⟨hp, ⟨compatibility_of_successive_data, hyPrimeBasic, hy, hy', _, hρ, _⟩, hIndexJ⟩ => ⟨hp, ?_⟩
  · have box := S.hA.box _ _ 1 _ one_pos (by exact_mod_cast h1) compatibility_of_successive_data hyPrimeBasic (grid_bounded_one_iff_integer_step.2 hy)
      (grid_bounded_one_iff_integer_step.2 hy')
    have := (S.d.summable_log_mul_map_vector one_pos compatibility_of_successive_data hyPrimeBasic (grid_bounded_one_iff_integer_step.2 hy)
      (grid_bounded_one_iff_integer_step.2 hy')).sum_le_tsum s fun P _ =>
        mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.map_vector_nonneg P _ _)
    have := mul_le_mul_of_nonneg_left (Real.log_le_self (x := 2 * ρ i / 1) (by positivity))
      (mul_nonneg hc (Nat.cast_nonneg (ρ i)))
    have h3 := pow_nonneg (by linarith : 0 ≤ R.J i) 3
    simp only [DegreeTheory.boxDegreeDefect] at box
    beta_reduce
    simp only [mul_comm (S.A.mapVector _ _ _)]
    linarith [S.d.D_nonneg (compatibility_of_successive_data.box hyPrimeBasic), mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Nat.cast_nonneg _) hρ 2) hc, mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith :
      1 ≤ R.J i) (by norm_num : 2 ≤ 3)) hc, mul_le_mul_of_nonneg_right hIndexJ h3]
  · refine (sq_le_one_iff₀ dist_nonneg).1 ((S.d.reduce_dist_sq_and_inner_le one_pos compatibility_of_successive_data hyPrimeBasic (grid_bounded_one_iff_integer_step.2 hy)
      (grid_bounded_one_iff_integer_step.2 hy') p.2).1.trans ?_)
    have hcol := ArithmeticModel.map_vector_nonneg p.2 (y p.1) (y' p.1)
    beta_reduce at hp
    rw [le_div_iff₀ (by nlinarith)] at hp
    nlinarith [mul_nonneg hcol (by linarith : 0 ≤ R.J p.1)]
private theorem eventually_le_scale_of_tenth_power {f : ℕ → ℝ} (h : f =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ)) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ R.J i := by
  obtain ⟨C, hC⟩ := h.bound
  have hIndexJ := GrowthScale.tendsto_scale_atTop (R := R)
  filter_upwards [hC,
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 10)).comp hIndexJ).eventually_ge_atTop C,
    hIndexJ.eventually_gt_atTop 0] with i hi hb h0
  have h1 := Real.rpow_nonneg h0.le (1 / 10 : ℝ)
  have e : R.J i ^ (9 / 10 : ℝ) * R.J i ^ (1 / 10 : ℝ) = R.J i := by
    rw [← Real.rpow_add h0]; norm_num
  replace hb : C ≤ R.J i ^ (9 / 10 : ℝ) := hb
  rw [Real.norm_of_nonneg h1] at hi
  linarith [Real.le_norm_self (f i), mul_le_mul_of_nonneg_right hb h1]
private theorem IsAdmissibleExtension.eventually_height_le_cube {y} (h : S.IsAdmissibleExtension y) :
    ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y i) ≤ R.J i ^ 3 := by
  obtain ⟨C, hC⟩ := h.height.bound
  filter_upwards [hC, eventually_le_scale_of_tenth_power ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left (max C 1)),
    FiltrationApproximation.eventually_one_le_J R] with i hi hl hIndexJ
  have hm := (le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right C 1)).trans hl
  have hJNonneg : 0 ≤ R.J i := by linarith
  rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_of_nonneg hJNonneg] at hi
  have h0 : (0 : ℝ) ≤ S.lam i := Nat.cast_nonneg _
  nlinarith [(Real.le_norm_self (S.d.D (y i))).trans hi, le_max_left C 1, mul_nonneg h0 hJNonneg,
    mul_nonneg (mul_nonneg h0 h0) hJNonneg, sq_nonneg (R.J i)]
theorem IntegralChangeOfBasis.box (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w') : S.IntegralChangeOfBasis (x ⊞ z) fun p => w p ⊞₂ w' p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  obtain ⟨ρ, hRhoMem, hρ⟩ := hy.1.range
  obtain ⟨ρ', hRhoPrimeMem, hRhoPrimeSpec⟩ := hy'.1.range
  have of_le : ∀ {u : S.A.M.F} {r r' : ℕ}, LocalModels.IsIntegerStep u r → r ≤ r' → LocalModels.IsIntegerStep u r' :=
    fun {u r r'} hu hr => ⟨hu.1, top_unique (hu.2.1 ▸ u.anti (by simpa using hr)),
      le_bot_iff.1 (hu.2.2 ▸ u.anti (by simpa using hr))⟩
  refine ⟨_, (DegreeCompatible.box hy hy').1, controlled_approx_of_dist_le ((const_is_little_o_scale 1).add (hn.add hn'))
    ((eventually_reduction_box_error_le (ρ := fun i => ρ i + ρ' i + 1) ?_).mono fun p hp =>
      (dist_triangle _ _ _).trans (add_le_add hp.2 (MetricCone.dist_box_eq_of_compatible _ _ _ _)))⟩
  filter_upwards [eventually_le_scale_of_tenth_power ((hρ.add hRhoPrimeSpec).add (FiltrationApproximation.const_isBigO_J_tenth R 1)),
    IsAdmissibleExtension.eventually_height_le_cube hy.1, IsAdmissibleExtension.eventually_height_le_cube hy'.1] with i hi hD hD'
  exact ⟨hy.1.fin i, hy'.1.fin i, of_le (hRhoMem i) (by omega), of_le (hRhoPrimeMem i) (by omega), by omega,
    by push_cast; linarith, hD, hD'⟩
theorem IntegralChangeOfBasis.smul (h : S.IntegralChangeOfBasis x w) (t : ℝ≥0) : S.IntegralChangeOfBasis (t • x) fun p => t • w p := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', -, controlled_approx_of_same_point, -⟩ := DegreeCompatible.smul hy t
  exact ⟨y', hy', controlled_approx_of_dist_le ((const_is_little_o_scale 2).add (hn.const_mul_left t)) (.of_forall fun p =>
    (dist_triangle _ (S.A.restrictValue p.2 (t • y p.1)) _).trans (add_le_add
      (((ArithmeticModel.lipschitz_reduce p.2).dist_le_mul _ _).trans (by simpa using controlled_approx_of_same_point p.1))
      (le_of_eq (by rw [ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul]))))⟩
theorem IntegralChangeOfBasis.modularAction (h : S.IntegralChangeOfBasis x w) (g : ProjectiveVarieties2) : S.IntegralChangeOfBasis (g • x) fun p => g p.1 • w p := by
  obtain ⟨y, hy, hn⟩ := h
  refine ⟨_, (DegreeCompatible.modularAction hy g).1, hn.congr_left fun p => ?_⟩
  simp only [EquivariantModel.smul_eq_actOn, ArithmeticModel.reduce_action]
  exact (((S.A.res p.2).isometry_actOn (g p.1)).dist_eq _ _).symm
theorem zero_reduction_rep : S.IntegralChangeOfBasis 0 fun _ => 0 := by
  have h0 : ∀ P, S.A.restrictValue P 0 = 0 := fun P => Filtration2.map_zero3 _ _ _
  exact ⟨fun _ => 0, zero_represents_zero, (const_is_little_o_scale 0).congr_left fun p => by simp [h0]⟩
private theorem tendsto_scaled_norm_reduce {y} (h : S.DegreeCompatible y x.1) :
    Tendsto (fun p => MetricCone.norm2 (S.A.restrictValue p.2 (y p.1)) / S.lam p.1) R.indexedPrimeFilter (𝓝 (norm2 x)) :=
  ((DegreeCompatible.tendsto_scaled_norm h).1.comp R.tendsto_fst_primesFilter).congr fun p => by
    simp only [Function.comp_apply, ArithmeticModel.norm_reduce]
private theorem DegreeCompatible.tendsto_scaled_reduction_dist {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) :
    Tendsto (fun p =>
    dist (S.A.restrictValue p.2 (y p.1)) (S.A.restrictValue p.2 (y' p.1)) / S.lam p.1) R.indexedPrimeFilter (𝓝 (dist x z)) := by
  obtain ⟨w, hw, hn⟩ := IntegralChangeOfBasis.box (reduction_rep_of_representative h) (reduction_rep_of_representative h')
  have lim := ((((tendsto_scaled_norm_reduce h).pow 2).const_mul 2).add (((tendsto_scaled_norm_reduce h').pow 2).const_mul 2)).sub
    ((tendsto_div_of_little_o_error hn (fun p => by unfold MetricCone.norm2; exact abs_dist_sub_le _ _ _) (tendsto_scaled_norm_reduce hw)
    (b := fun p => MetricCone.norm2 (S.A.restrictValue p.2 (y p.1) ⊞₂ S.A.restrictValue p.2 (y' p.1)))).pow 2) |>.sqrt
  rw [show 2 * norm2 x ^ 2 + 2 * norm2 z ^ 2 - norm2 (x ⊞ z) ^ 2 = dist x z ^ 2 by
    rw [GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum, GramCone.norm_sq_eq_weighted_step_sum, GramCone.gram_box_self2, GramCone.dist_sq_eq_integral_shiftOverlap]; ring,
    Real.sqrt_sq dist_nonneg] at lim
  refine lim.congr fun p => ?_
  rw [← Real.sqrt_sq (div_nonneg dist_nonneg (Nat.cast_nonneg (S.lam p.1)))]
  simp only [div_pow, MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.normOf_box_sq]
  ring_nf
theorem IntegralChangeOfBasis.tendsto_dist_ultraproduct (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w') :
    Tendsto (fun p => dist (w p) (w' p) / S.lam p.1) R.indexedPrimeFilter (𝓝 (dist x z)) := by
  obtain ⟨y, hy, hn⟩ := h
  obtain ⟨y', hy', hn'⟩ := h'
  refine tendsto_div_of_little_o_error (hn.add hn') (fun p => ?_) (DegreeCompatible.tendsto_scaled_reduction_dist hy hy')
  beta_reduce
  rw [← Real.dist_eq]
  exact dist_dist_dist_le _ _ _ _
theorem IntegralChangeOfBasis.tendsto_scaled_norm (h : S.IntegralChangeOfBasis x w) :
    Tendsto (fun p => MetricCone.norm2 (w p) / S.lam p.1) R.indexedPrimeFilter (𝓝 (norm2 x)) := by
  obtain ⟨y, hy, hn⟩ := h
  refine tendsto_div_of_little_o_error hn (fun p => ?_) (tendsto_scaled_norm_reduce hy)
  beta_reduce
  exact abs_dist_sub_le _ _ _
theorem IntegralChangeOfBasis.tendsto_scaled_inner (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w') :
    Tendsto (fun p => MetricCone.pairing2 (w p) (w' p) / (S.lam p.1 : ℝ) ^ 2) R.indexedPrimeFilter (𝓝 (pairing2 x z)) := by
  have lim := ((h.tendsto_scaled_norm.pow 2).add (h'.tendsto_scaled_norm.pow 2)).sub
    ((h.tendsto_dist_ultraproduct h').pow 2) |>.div_const 2
  rw [← GramCone.inner_eq_integral_mul] at lim
  refine lim.congr fun p => ?_
  simp only [MetricCone.pairing2, div_pow]
  ring
theorem IntegralChangeOfBasis.unique2 (h : S.IntegralChangeOfBasis x w) (h' : S.IntegralChangeOfBasis z w) : x = z := by
  have lim := h.tendsto_dist_ultraproduct h'
  simp only [dist_self, zero_div] at lim
  exact dist_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds lim).symm
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
