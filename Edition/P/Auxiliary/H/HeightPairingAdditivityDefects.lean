/- Reading edition
Proves that height and the base pairing are additive under box sums of comparable
filtrations. The weighted join defect is nonnegative and the adjusted degree is shown to
be supermodular up to that defect.
-/

module

public import P.Filtrations.U.UltralimitHeightsOfSubspaceSequences
import P.Auxiliary.B.BoxSumStepSumsAndDegreeAdditivity
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.T.TruncationOfBoundedRepresentatives
import P.Auxiliary.R.RankDistancePrimeSlopeEstimates

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone ValuedLattice

namespace FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.SubmoduleSequence}

theorem box_steps_and_sum_of_comparable {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : LocalModels.IsIntegerStep y ρ) (h' : LocalModels.IsIntegerStep y' ρ')
    (hc : StepsComparable y y') (φ : S.A.M.Sub Unit → ℝ) :
    LocalModels.IsIntegerStep (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', BoxAdditivity.sum_steps_box_eq h h' hc φ⟩

theorem DegreeCompatible.height_box_eq_add_of_comparable (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', hRho, -⟩ := h'.1.range
  refine ultrafilterLimit_eq_of_tendsto (((IsAdmissibleExtension.tendsto_height_and_nonneg h.1).1.add (IsAdmissibleExtension.tendsto_height_and_nonneg h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [BoxAdditivity.height_box_le_add S.d (h.1.fin i) (h'.1.fin i) (hρ i) (hRho i) hi, add_div]

private theorem DegreeCompatible.exists_degree_compatible_truncation_steps (h : S.DegreeCompatible y x.1) (a : ℕ) : ∃ w, S.DegreeCompatible w (S.truncate2 a x).1 ∧
    (∀ i, LocalModels.IsIntegerStep (w i) (2 * a * S.lam i)) ∧ ∀ i, BoxAdditivity.StepsIn (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w hFinite31 hD hd hI hs using fun i =>
    BoxAdditivity.exists_truncate_rep_stepsIn S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, LocalModels.IsIntegerStep (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := DegreeCompatible.truncate2 (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : AuxiliaryTheory.mass2 (S.A.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_pi, S.A.mass]; simp
  have hCoordDiffLeFive : ∀ i, |(w i).mean2 - (y' i).mean2| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [Filtration2.dist_sq_eq_truncation_add_degree hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.IsAdmissibleExtension w :=
    { fin := hFinite31
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := FiltrationApproximation.isLittleO_lambda_of_div_tendsto S (by simpa [sub_div] using
        (FiltrationApproximation.tendsto_div_lambda_of_bounded S (.of_forall hCoordDiffLeFive)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.D_nonneg, hFinite31 i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, DegreeCompatible.of_uniform_approx hy' adm (FiltrationApproximation.tendsto_div_lambda_of_bounded S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem tendsto_laurentCorrection_basePairing {w : ℕ → S.A.M.F} (h : S.DegreeCompatible y x.1) (hw : S.DegreeCompatible w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, LocalModels.IsIntegerStep (y i) (ρ i)) (boundedBy_dual : ∀ i, LocalModels.IsIntegerStep (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.laurentVolumeCorrection (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.basePairing x z)) := by
  have key := (S.infinite_stage_factor_spec inf_u0_withinBounds_and_depth.1).laurentVolumeCorrection x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, boundedBy_dual i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [basePairing] using key
  filter_upwards [FiltrationApproximation.eventually_one_le_J R] with i hIndexJ
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem basePairing_truncate_box_add (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.basePairing (S.truncate2 a x ⊞ S.truncate2 a x') (S.truncate2 a z) =
      S.basePairing (S.truncate2 a x) (S.truncate2 a z) + S.basePairing (S.truncate2 a x') (S.truncate2 a z) := by
  obtain ⟨w, hw, hWRep, hWSteps⟩ := DegreeCompatible.exists_degree_compatible_truncation_steps h a
  obtain ⟨w', hw', hStepsEq, hOtherWSteps⟩ := DegreeCompatible.exists_degree_compatible_truncation_steps h' a
  obtain ⟨v, hv, hVRep, -⟩ := DegreeCompatible.exists_degree_compatible_truncation_steps (S.rep_spec2 z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (tendsto_laurentCorrection_basePairing (hw.box hw').1 hv (fun i => (hWRep i).box (hStepsEq i)) hVRep
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((tendsto_laurentCorrection_basePairing hw hv hWRep hVRep t t).add (tendsto_laurentCorrection_basePairing hw' hv hStepsEq hVRep t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [BoxAdditivity.laurentVolumeCorrection_box_add S.d (hWRep i) (hStepsEq i) ((hWSteps i).comparable_of_steps_from (hOtherWSteps i) hi), add_div]

theorem DegreeCompatible.basePairing_box_add_of_comparable (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (y i) (y' i)) (z : S.X) : S.basePairing (x ⊞ x') z = S.basePairing x z +
        S.basePairing x' z := by
  have hl := S.additionLawsExistIff (inf_u0_withinBounds_and_depth (R := R)).1
  have hTendstoSelf : ∀ u : S.X, Tendsto (fun a : ℕ => S.truncate2 a u) atTop (𝓝 u) :=
    fun u => (S.tendsto_truncate2 u).comp tendsto_natCast_atTop_atTop
  have hTendstoZ := (hl.continuous_proj.tendsto z).comp (hTendstoSelf z)
  have L := hl.tendsto_pairing2 ((GramCone.continuous_box.tendsto _).comp ((hTendstoSelf x).prodMk_nhds (hTendstoSelf x'))) hTendstoZ
  exact tendsto_nhds_unique L (((hl.tendsto_pairing2 (hTendstoSelf x) hTendstoZ).add (hl.tendsto_pairing2 (hTendstoSelf x') hTendstoZ)).congr
    fun a => (basePairing_truncate_box_add h h' hc z a).symm)

private theorem weighted_join_defect_nonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem eventually_one_le_scale_product : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.tendsto_lambda_atTop.eventually_ge_atTop 1), R.hU (R.hIndexJ.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem AdmissibleSubspaceSequence.tendsto_normalized_join_defect (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.localJoinDefect ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.joinDefect T T')) := by
  have e := ((h.sup2 h').tendsto_normalized_degree.add (h.inf2 h').tendsto_normalized_degree).sub (h.tendsto_normalized_degree.add h'.tendsto_normalized_degree)
  refine tendsto_ultrafilterLimit_of_bounded _ (C := S.degree4 (T ⊔ T') + S.degree4 (T ⊓ T') - (S.degree4 T + S.degree4 T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.eventually_one_le_scale_product] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.sup_left (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (weighted_join_defect_nonneg _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem AdmissibleSubspaceSequence.joinDefect_nonneg (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') : 0 ≤ S.joinDefect T T' :=
  ge_of_tendsto (h.tendsto_normalized_join_defect h') (S.eventually_one_le_scale_product.mono fun _ hi =>
    div_nonneg (weighted_join_defect_nonneg _ _) (by linarith))

private theorem AdmissibleSubspaceSequence.tendsto_indicator_box_degree_defect (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') :
    Tendsto (fun i => S.d.boxDegreeDefect (S.shiftedIndicator T i) (S.shiftedIndicator T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.degree4 (T ⊔ T') + S.degree4 (T ⊓ T') - S.degree4 T - S.degree4 T' - S.joinDefect T T')) := by
  refine Tendsto.congr' ?_ (((((h.sup2 h').tendsto_normalized_degree.add (h.inf2 h').tendsto_normalized_degree).sub
    h.tendsto_normalized_degree).sub h'.tendsto_normalized_degree).sub (h.tendsto_normalized_join_defect h'))
  filter_upwards [eventually_one_le_scale_product (S := S)] with i hi
  rw [shiftedIndicator, shiftedIndicator, BoxAdditivity.boxDegreeDefect_scaled_indicator S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem indicator_steps_comparable_of_le (le : T' ≤ T) (i : ℕ) : StepsComparable (S.shiftedIndicator T i) (S.shiftedIndicator T' i) :=
  ((BoxAdditivity.stepsIn_smul _ _).translate2 _).comparable_of_steps_from ((BoxAdditivity.stepsIn_smul _ _).translate2 _)
    (BoxAdditivity.indicator_comparable_of_le (le i))

theorem AdmissibleSubspaceSequence.adjustedDegree_supermodular (h : S.AdmissibleSubspaceSequence T) (h' : S.AdmissibleSubspaceSequence T') (z : S.X) :
    S.adjustedDegree z T + S.adjustedDegree z T' + S.joinDefect T T' ≤ S.adjustedDegree z (T ⊔ T') + S.adjustedDegree z (T ⊓ T') := by
  have key := infinite_defect_le_limit (S := S) (c := 1) (inf_u0_withinBounds_and_depth (R := R)).1 rfl (S.exists_geometric_base_change.ν (P₀ R) z)
    h.shiftedIndicator_represents h'.shiftedIndicator_represents (by simpa using shiftedIndicator_isIntegerStep T) (by simpa using shiftedIndicator_isIntegerStep T')
    (.of_forall fun _ => le_rfl) (h.tendsto_indicator_box_degree_defect h')
  have := (h.sup2 h').shiftedIndicator_represents.basePairing_box_add_of_comparable (h.inf2 h').shiftedIndicator_represents (.of_forall (indicator_steps_comparable_of_le inf_le_sup)) z
  rw [(inf_u0_withinBounds_and_depth (R := R)).2, one_mul] at key
  rw [← h.subspace_add_eq_sup_add_inf h'] at this
  change S.basePairing _ z + S.basePairing _ z - S.basePairing _ z ≤ _ at key
  simp only [adjustedDegree]
  linarith

theorem scale_transfer_props (S : FinitePlace2 R) : S.exists_geometric_base_change.InfiniteDepthScaling := by
  intro u u' ξ hXi x z hu hu' e
  set t : ℝ := ξ * (Place2.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (FiltrationApproximation.eventually_one_le_J R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.ExpBounded (constantLift c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.budget (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.ultralimit_eq_of_tendsto <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          GrowthScale.tendsto_scale_atTop).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.laurent_limit_eq_depth_mul_pairing hac hc u ξ x z hu hs).symm.trans (S.laurent_limit_eq_depth_mul_pairing hac hc u' hXi x z hu' (hs.trans e))

end FinitePlace2
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
