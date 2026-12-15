/- Reading edition
Proves superadditivity of height minus place pairings, product-place distance bounds, and
identification of both finite-place pairings and infinite-place Laurent volume correction
limits with depth-scaled stage factor pairings.
-/

module

public import P.Auxiliary.F.FiniteAndInfiniteStageFactorSelection
import P.Auxiliary.P.PrimeWeightedValuationPairingEstimates
import P.Auxiliary.W.WeightedLocalDegreeDefectBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
theorem neg_D_add_sum_pairing_superadd {ι : Type} [Fintype ι] (𝔭 : ι → Place2) (p : ∀ a, (S.stageFactor (𝔭 a)).B) (x z : S.X)
    (h : ∀ a, (𝔭 a).withinBounds R) (hd : Pairwise fun a a' => (𝔭 a).IsCoprime2 R (𝔭 a')) :
    (-S.D x + ∑ a, (𝔭 a).depth R * (S.stageFactor _).busemannSlope x (p a)) + (-S.D z + ∑ a, (𝔭 a).depth R * (S.stageFactor _).busemannSlope z (p a)) ≤
      -S.D (x ⊞ z) + ∑ a, (𝔭 a).depth R * (S.stageFactor _).busemannSlope (x ⊞ z) (p a) := by
  have := sum_weighted_defects_le h hd p x z
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at this
  linarith
theorem dist_prod_place_map_le (Ps : ℕ → Finset ℕ) (x y : S.X) (e : ℝ) (hP : ∀ i, ∀ P ∈ Ps i, P.Prime)
    (h : (Place2.fin fun i => ∏ P ∈ Ps i, P).withinBounds R) (he : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) →
      dist ((S.stageFactor (.fin P)).ν x) ((S.stageFactor (.fin P)).ν y) ≤ e) :
    dist ((S.stageFactor (.fin fun i => ∏ P ∈ Ps i, P)).ν x) ((S.stageFactor (.fin fun i => ∏ P ∈ Ps i, P)).ν y) ≤ e := by
  obtain ⟨P, mem, le⟩ := S.exists_prime_dist_ge h (fun i => squarefree_prod_primes (hP i)) x y
  exact le.trans (he P (mem.mono fun i hi => Nat.primeFactors_prod (hP i) ▸ hi))

private theorem tendsto_log_mul_prod_div {u : ℕ → ℕ} {p q : ℕ → ℝ} {d p₀ q₀ : ℝ}
    (hu : Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 d))
    (hp : Tendsto (fun i => p i / S.lam i) (R.U : Filter ℕ) (𝓝 p₀))
    (hq : Tendsto (fun i => q i / S.lam i) (R.U : Filter ℕ) (𝓝 q₀)) :
    Tendsto (fun i => Real.log |((u i : ℤ) : ℝ)| * (p i * q i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (d * (p₀ * q₀))) :=
  (hu.mul (hp.mul hq)).congr fun i => by rw [Int.cast_natCast, Nat.abs_cast]; ring

private theorem eventually_lam_sq_mul_J_nonneg : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i :=
  S.eventually_one_le_lam_and_J.mono fun _ h => mul_nonneg (sq_nonneg _) (zero_le_one.trans h.2)

private theorem exists_tendsto_dom_sub_finitePair {v : ℕ → ℕ} (hWitness : R.batchedBoxRep (constantLift v)) {x z x' z' : S.X} {y w y' w'}
    (hy : S.DegreeCompatible y x.1) (hw : S.DegreeCompatible w z.1) (hy' : S.DegreeCompatible y' x'.1) (hw' : S.DegreeCompatible w' z'.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((Place2.fin v).depth R * (dist x x' * norm2 z + norm2 x' * dist z z'))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), S.A.auxiliary_structure_of_components (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) -
        S.A.auxiliary_structure_of_components (v i) (y' i) (w' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ f i := by
  rw [mul_add]
  refine ⟨_, (S.tendsto_log_mul_prod_div hWitness.tendsto_scaled_log_increment.1 (hy.tendsto_dist_div_lam hy') hw.tendsto_norm_div_lam).add
    (S.tendsto_log_mul_prod_div hWitness.tendsto_scaled_log_increment.1 hy'.tendsto_norm_div_lam (hw.tendsto_dist_div_lam hw')), ?_⟩
  filter_upwards [S.eventually_lam_sq_mul_J_nonneg] with i hi
  rw [← sub_div, ← add_div, ← mul_add]
  exact div_le_div_of_nonneg_right (ArithmeticModel.valuation_pairing_sub_le _ _ _ _ _) hi

private theorem exists_tendsto_dom_abs_finitePair {v : ℕ → ℕ} (hWitness : R.batchedBoxRep (constantLift v)) {x z : S.X} {y w}
    (hy : S.DegreeCompatible y x.1) (hw : S.DegreeCompatible w z.1) :
    ∃ f : ℕ → ℝ, Tendsto f (R.U : Filter ℕ) (𝓝 ((Place2.fin v).depth R * (norm2 x * norm2 z))) ∧
      ∀ᶠ i in (R.U : Filter ℕ), |S.A.auxiliary_structure_of_components (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)| ≤ f i := by
  refine ⟨_, S.tendsto_log_mul_prod_div hWitness.tendsto_scaled_log_increment.1 hy.tendsto_norm_div_lam hw.tendsto_norm_div_lam, ?_⟩
  filter_upwards [S.eventually_lam_sq_mul_J_nonneg] with i hi
  rw [abs_div, abs_of_nonneg hi]
  exact div_le_div_of_nonneg_right (ArithmeticModel.abs_valuation_pairing_le _ _ _) hi

private theorem tendsto_finitePair_ultralimit {v : ℕ → ℕ} (hWitness : R.batchedBoxRep (constantLift v)) {x z : S.X} {y w}
    (hy : S.DegreeCompatible y x.1) (hw : S.DegreeCompatible w z.1) :
    Tendsto (fun i => S.A.auxiliary_structure_of_components (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (exists_ultrafilter_limit R.U fun i => S.A.auxiliary_structure_of_components (v i) (y i) (w i) / ((S.lam i : ℝ) ^ 2 * R.J i))) := by
  obtain ⟨f, lim, le⟩ := S.exists_tendsto_dom_abs_finitePair hWitness hy hw
  refine tendsto_ultrafilterLimit_of_bounded R.U (C := (Place2.fin v).depth R * (norm2 x * norm2 z) + 1) ?_
  filter_upwards [le, lim.eventually_lt_const (lt_add_one _)] with i h₁ h₂ using h₁.trans h₂.le

theorem tendsto_finitePair_limit {v : ℕ → ℕ} (hWitness : R.batchedBoxRep (constantLift v)) {x z : S.X} {y y'} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1) :
    Tendsto (fun i => S.A.auxiliary_structure_of_components (v i) (y i) (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.normalizedPairLimit v x z)) := by
  have lim := S.tendsto_finitePair_ultralimit hWitness h h'
  have hJoin := S.tendsto_finitePair_ultralimit hWitness (S.rep_spec2 x) (S.rep_spec2 z)
  obtain ⟨f, hf, le⟩ := S.exists_tendsto_dom_sub_finitePair hWitness h h' (S.rep_spec2 x) (S.rep_spec2 z)
  obtain ⟨g, hg, le'⟩ := S.exists_tendsto_dom_sub_finitePair hWitness (S.rep_spec2 x) (S.rep_spec2 z) h h'
  simp only [dist_self, zero_mul, mul_zero, add_zero] at hf hg
  have up := le_of_tendsto_of_tendsto (lim.sub hJoin) hf le
  have low := le_of_tendsto_of_tendsto (hJoin.sub lim) hg le'
  exact lim.mono_right (le_of_eq (congrArg 𝓝 (le_antisymm (sub_nonpos.1 up) (sub_nonpos.1 low))))

private theorem finitePair_eq_depth_mul_pairing {u : ℕ → ℕ} (hu : (Place2.fin u).withinBounds R) (y z : S.X) :
    S.normalizedPairLimit u y z = (Place2.fin u).depth R * (S.stageFactor _).busemannSlope y ((S.stageFactor (.fin u)).ν z) := by
  obtain ⟨b, e⟩ := (S.finite_stage_factor_spec hu).factorizationSpec z _ (S.rep_spec2 z)
  rw [e]
  refine ultrafilterLimit_eq_of_tendsto ((S.tendsto_div_lam_sq_J hu ((S.finite_stage_factor_spec hu).tendstoSpec y _ _ (S.rep_spec2 y) b)).congr' ?_)
  filter_upwards [hu.1] with i hi
  have h0 : u i ≠ 0 := fun h => by simp [Place2.u, h] at hi
  rw [ArithmeticModel.valuationPairing_eq_finite_sum (Int.natCast_ne_zero.2 h0) _ _ (supportFunction (u i)) fun ℓ hℓ =>
    mem_primeSupport_iff.2 (Nat.mem_primeFactors.2 ⟨ℓ.2, Int.natCast_dvd_natCast.1 hℓ, h0⟩)]
  refine congrArg (· / _) (Finset.sum_congr rfl fun ℓ _ => ?_)
  rw [ArithmeticModel.localValuationPairing, padicValInt.of_nat, Nat.factorization_def _ ℓ.2]

theorem finitePair_mul_pow_eq (v v' u : ℕ → ℕ) (r : ℕ) (y z : S.X) (e : ∀ i, v i = v' i * u i ^ r) (hu : (Place2.fin u).withinBounds R)
    (hd : (Place2.fin v').depth R = 0) (hWitness : R.batchedBoxRep (constantLift v')) (h0 : ∀ᶠ i in (R.U : Filter ℕ), v' i ≠ 0) :
    S.normalizedPairLimit v y z = (Place2.fin u).depth R * (S.stageFactor _).busemannSlope y ((S.stageFactor (.fin u)).ν ((r : ℝ≥0) • z)) := by
  obtain ⟨w, hw, -, hwSmul, -⟩ := (S.rep_spec2 z).smul (r : ℝ≥0)
  have lim := S.tendsto_finitePair_limit hu.2.1 (z := (r : ℝ≥0) • z) (S.rep_spec2 y) hw
  have small : Tendsto (fun i => dist (w i) ((r : ℝ≥0) • S.rep z i) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    squeeze_zero (fun i => by positivity) (fun i => div_le_div_of_nonneg_right (hwSmul i) (Nat.cast_nonneg _))
      (tendsto_const_nhds.div_atTop S.tendsto_lam_atTop2)
  have depth : Tendsto (fun i => Real.log (v' i) / R.J i) (R.U : Filter ℕ) (𝓝 0) := hd ▸ hWitness.tendsto_scaled_log_increment.1
  have err := (S.tendsto_log_mul_prod_div depth (S.rep_spec2 y).tendsto_norm_div_lam (S.rep_spec2 z).tendsto_norm_div_lam).add
    (S.tendsto_log_mul_prod_div hu.tendsto_log_div_J (S.rep_spec2 y).tendsto_norm_div_lam small)
  simp only [zero_mul, mul_zero, add_zero] at err
  rw [← S.finitePair_eq_depth_mul_pairing hu]
  refine ultrafilterLimit_eq_of_tendsto (lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ err))
  filter_upwards [S.eventually_lam_sq_mul_J_nonneg, h0, hu.1] with i hi hv' hi₂
  have hu0 : u i ≠ 0 := fun h => by simp [Place2.u, h] at hi₂
  rw [dist_comm, Real.dist_eq, ← sub_div, ← add_div, abs_div, abs_of_nonneg hi, e, Nat.cast_mul, Nat.cast_pow]
  exact div_le_div_of_nonneg_right
    (ArithmeticModel.valuation_pairing_mul_pow_diff_le (Int.natCast_ne_zero.2 hv') (Int.natCast_ne_zero.2 hu0) r _ _ _) hi
theorem finitePair_eq_zero_of_depth_zero (v) (y z : S.X) (hd : (Place2.fin v).depth R = 0) (hWitness : R.batchedBoxRep (constantLift v)) : S.normalizedPairLimit v y z = 0 := by
  obtain ⟨f, lim, le⟩ := S.exists_tendsto_dom_abs_finitePair hWitness (S.rep_spec2 y) (S.rep_spec2 z)
  rw [hd, zero_mul] at lim
  exact ultrafilterLimit_eq_of_tendsto (squeeze_zero_norm' le lim)
theorem finitePair_sub_le (v) (y z y' z' : S.X) (hWitness : R.batchedBoxRep (constantLift v)) : S.normalizedPairLimit v y z - S.normalizedPairLimit v y' z' ≤
    (Place2.fin v).depth R * (dist y y' * norm2 z + norm2 y' * dist z z') := by
  obtain ⟨f, lim, le⟩ := S.exists_tendsto_dom_sub_finitePair hWitness (S.rep_spec2 y) (S.rep_spec2 z) (S.rep_spec2 y') (S.rep_spec2 z')
  exact le_of_tendsto_of_tendsto ((S.tendsto_finitePair_limit hWitness (S.rep_spec2 y) (S.rep_spec2 z)).sub
    (S.tendsto_finitePair_limit hWitness (S.rep_spec2 y') (S.rep_spec2 z'))) lim le

private theorem u0_bounds {i : ℕ} (h : 1 ≤ R.J i) :
    2 ≤ u₀ R i ∧ R.J i ≤ Real.log (u₀ R i) ∧ (u₀ R i : ℝ) ≤ Real.exp (R.J i + 1) := by
  have low : Real.exp (R.J i) ≤ u₀ R i := Nat.le_ceil _
  have up : (u₀ R i : ℝ) < Real.exp (R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have two := Real.add_one_le_exp (R.J i)
  refine ⟨by exact_mod_cast (by linarith : (2 : ℝ) ≤ u₀ R i),
    (Real.le_log_iff_exp_le (by linarith)).2 low, ?_⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp (1 : ℝ)]

theorem inf_u0_withinBounds_and_depth : (Place2.inf (u₀ R)).withinBounds R ∧ (Place2.inf (u₀ R)).depth R = 1 := by
  have ev := R.tendsto_scale_atTop.eventually_ge_atTop 1
  have depth : (Place2.inf (u₀ R)).depth R = 1 := by
    have up : Tendsto (fun i => 1 + 1 / R.J i) (R.U : Filter ℕ) (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop R.tendsto_scale_atTop (a := 1)).const_add 1
    refine GrowthScale.approximable_and_limit_eq (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_)
    · filter_upwards [ev] with i hi using (one_le_div (by linarith)).2 (u0_bounds hi).2.1
    · filter_upwards [ev] with i hi
      obtain ⟨two, -, le⟩ := u0_bounds hi
      rw [one_add_div (by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.log_le_iff_le_exp (by exact_mod_cast two_pos.trans_le two)).2 le) (by linarith)
  refine ⟨⟨ev.mono fun i hi => (u0_bounds hi).1, ⟨2, ev.mono fun i hi => ?_⟩, fun _ _ => depth ▸ one_pos⟩, depth⟩
  rw [Place2.u, constantLift, Int.cast_natCast, Nat.abs_cast]
  exact (u0_bounds hi).2.2.trans (Real.exp_le_exp.2 (by linarith))

variable {a c : ℕ → ℕ} (hac : ∀ i, 0 < a i ∧ a i ≤ c i) (hc : R.batchedBoxRep (constantLift c))
include hac hc
omit hc in
private theorem one_le_div_rat (i : ℕ) : (1 : ℚ) ≤ c i / a i :=
  (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)

private theorem tendsto_log_div_and_budget_nonneg : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
    (𝓝 (R.budget fun i => Real.log (c i / a i))) ∧ 0 ≤ R.budget fun i => Real.log (c i / a i) := by
  have ev : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (c i / a i) / R.J i ∧
      Real.log (c i / a i) / R.J i ≤ Real.log (c i) / R.J i := by
    filter_upwards [R.tendsto_scale_atTop.eventually_ge_atTop 0] with i hi
    have one : (1 : ℝ) ≤ c i / a i :=
      (one_le_div (by exact_mod_cast (hac i).1)).2 (by exact_mod_cast (hac i).2)
    exact ⟨div_nonneg (Real.log_nonneg one) hi, div_le_div_of_nonneg_right (Real.log_le_log (by linarith)
      (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (hac i).1))) hi⟩
  have lim : Tendsto (fun i => Real.log (c i / a i) / R.J i) (R.U : Filter ℕ)
      (𝓝 (R.budget fun i => Real.log (c i / a i))) := by
    refine GrowthScale.tendsto_ultralimit_of_bounded (C := R.budget (fun i => Real.log (c i)) + 1) ?_
    filter_upwards [ev, hc.tendsto_scaled_log_increment.1.eventually_lt_const (lt_add_one _)] with i hi lt
    rw [abs_of_nonneg hi.1]
    exact hi.2.trans lt.le
  exact ⟨lim, ge_of_tendsto lim (ev.mono fun _ h => h.1)⟩

private theorem tendsto_laurentVolumeCorrection {u : ℕ → ℕ} {ξ : ℝ≥0} (hu : (Place2.inf u).withinBounds R)
    (hξ : R.budget (fun i => Real.log (c i / a i)) = ξ * (Place2.inf u).depth R)
    {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.laurentVolumeCorrection (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((Place2.inf u).depth R * (S.stageFactor _).busemannSlope x ((S.stageFactor (.inf u)).ν (ξ • z)))) := by
  have hd := hu.2.2 u rfl
  have ratio := (tendsto_log_div_and_budget_nonneg hac hc).1.div hu.tendsto_log_div_J hd.ne'
  rw [hξ, mul_div_cancel_right₀ _ hd.ne'] at ratio
  refine S.tendsto_div_lam_sq_J hu (((S.infinite_stage_factor_spec hu).laurentVolumeCorrection x z y y' ρ ρ' e (fun i => c i / a i) ξ h h' ?_
    (ratio.congr' ?_)).congr fun i => by rw [mul_comm]; rfl)
  · filter_upwards [hρ] with i ⟨h₁, h₂, h₃, h₄⟩ using ⟨h₁, h₂, h₃, h₄, (one_le_div_rat hac i).trans (le_abs_self _)⟩
  · filter_upwards [S.eventually_one_le_lam_and_J] with i ⟨_, hIndexJ⟩
    rw [Pi.div_apply, div_div_div_cancel_right₀ (by linarith), Real.log_abs, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_natCast]
    rfl

theorem tendsto_laurent_correction_limit {x z : S.X} {y y'} {ρ ρ' : ℕ → ℕ} {e : ℝ} (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' z.1)
    (hρ : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (y i) (ρ i) ∧ LocalModels.IsIntegerStep (y' i) (ρ' i) ∧ (ρ i : ℝ) ≤ e * S.lam i ∧
      (ρ' i : ℝ) ≤ e * S.lam i) :
    Tendsto (fun i => S.d.laurentVolumeCorrection (y i) (y' i) (ρ i) (ρ' i) (c i / a i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.logRatioPairing a c x z)) := by
  have lim := S.tendsto_laurentVolumeCorrection hac hc (ξ := (R.budget fun i => Real.log (c i / a i)).toNNReal) inf_u0_withinBounds_and_depth.1
    (by rw [inf_u0_withinBounds_and_depth.2, mul_one, Real.coe_toNNReal _ (tendsto_log_div_and_budget_nonneg hac hc).2]) h h' hρ
  rwa [inf_u0_withinBounds_and_depth.2, one_mul] at lim
theorem laurent_limit_eq_depth_mul_pairing (u : ℕ → ℕ) (ξ : ℝ≥0) (y z : S.X) (hu : (Place2.inf u).withinBounds R)
    (hξ : R.budget (fun i => Real.log (c i / a i)) = ξ * (Place2.inf u).depth R) :
    S.logRatioPairing a c y z = (Place2.inf u).depth R * (S.stageFactor _).busemannSlope y ((S.stageFactor (.inf u)).ν (ξ • z)) := by
  refine tendsto_nhds_unique ((S.additionLawsExistIff inf_u0_withinBounds_and_depth.1).tendsto_pairing_truncate _ y z)
    ((((S.additionLawsExistIff hu).tendsto_pairing_truncate ξ y z).const_mul _).congr fun A => ?_)
  obtain ⟨w, hw, -, int⟩ := exists_rep_integer_step (truncate_mem A y) (Nat.le_ceil _)
  obtain ⟨w', hw', -, hwCeil⟩ := exists_rep_integer_step (truncate_mem A z) (Nat.le_ceil _)
  have hρ := Eventually.of_forall (f := (R.U : Filter ℕ)) fun i =>
    And.intro (int i) (And.intro (hwCeil i) (And.intro (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le
      (Nat.cast_mul (α := ℝ) ⌈2 * A⌉₊ (S.lam i)).le))
  exact tendsto_nhds_unique (S.tendsto_laurentVolumeCorrection hac hc hu hξ hw hw' hρ) (S.tendsto_laurent_correction_limit hac hc hw hw' hρ)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
