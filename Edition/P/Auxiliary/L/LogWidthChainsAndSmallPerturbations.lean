/- Reading edition
Derives admissible widths from normalized limits, proves stability of box laws under small
approximately independent perturbations, and constructs descending logarithmic width
chains.
-/

module

public import P.Auxiliary.L.LevelWeightsAndLocalPairingConditions
import P.Auxiliary.R.RankDistanceNumeratorBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.BlockLocalApproximation
open GrowthScale
variable {R : GrowthScale}

theorem le_of_forall_small_nnreal_error {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le

theorem eventually_le_of_div_J_limits {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
  exact ((div_lt_div_iff_of_pos_right hIndexJ).1 hi).le

theorem admissible_of_div_J_limit {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.AdmissibleLogWidth f :=
  (admissible_of_tendsto_div_scale (eventually_le_of_div_J_limits ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_scale_atTop)
    hf h0) h2 hf).1

theorem small_below_exp_div_J {Y : IntegerProcess} (hY : R.Small2 Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.ImportedBelow Y fun i => Real.exp (f i) / R.J i := by
  refine IsInverseScaleError.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [eventually_le_of_div_J_limits (RankDistanceEstimates.tendsto_linear_log_div_J (s / 2) 1) hf (half_lt_self h0), ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hIndexJ, ← Real.exp_log hIndexJ, ← Real.exp_add, Real.exp_log hIndexJ]
  exact Real.exp_le_exp.2 (by linarith)

theorem boxLaw_add_small {Z Y : IntegerProcess} {z} (hDataZ : R.BoxLaw Z z) (hz : 0 < R.budget z) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.Small2 Y) : R.BoxLaw (Z + Y) z := by
  have ind : R.ApproxIndependent Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => total_variation_nonneg _ _) fun i => ?_
    have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((measurable_of_local (hDataZ.1 () i)).prodMk (measurable_of_local (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (measurable_of_local (hY i))] at this
  refine (box_indep_add_small_shift hDataZ (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using small_below_exp_div_J hb (hDataZ.2.1 ()).tendsto_pairing hz

theorem exists_inf_depth_eq {s : ℝ} (hs : 0 < s) : ∃ u, (Place2.inf u).withinBounds R ∧ (Place2.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 2] with i hIndexJ
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (Place2.inf u).depth R = s := by
    refine GrowthScale.ultralimit_eq_of_tendsto
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (RankDistanceEstimates.tendsto_linear_log_div_J s 0) (RankDistanceEstimates.tendsto_linear_log_div_J s 1) ?_ ?_)
    · filter_upwards [ModularEquidistribution.eventually_J_pos] with i hIndexJ
      refine div_le_div_of_nonneg_right ?_ hIndexJ.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hIndexJ.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [ModularEquidistribution.eventually_J_pos] with i hIndexJ
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hIndexJ)
  · filter_upwards [up, ModularEquidistribution.eventually_J_pos] with i hi hIndexJ
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hIndexJ.le]

noncomputable def chainIndex (R : GrowthScale) (𝔭 : Place2) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))

variable {𝔭 : Place2} {z : ℕ → ℝ}

theorem chainIndex_zero : chainIndex R 𝔭 z 0 = z := by
  funext i
  simp [chainIndex]

private theorem tendsto_log_add_mul_log_div_scale (hWithinBounds3 : 𝔭.withinBounds R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, Place2.depth] using
    hWithinBounds3.2.1.tendsto_log_div.1.add (RankDistanceEstimates.tendsto_log_J_div_J2.const_mul k)

theorem tendsto_scale_shift_div_J (hWithinBounds3 : 𝔭.withinBounds R) (hz : R.AdmissibleLogWidth z) (α : ℕ) :
    Tendsto (fun i => chainIndex R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z - α * 𝔭.depth R)) := by
  simpa only [chainIndex, sub_div, mul_div_assoc] using hz.tendsto_pairing.sub ((tendsto_log_add_mul_log_div_scale hWithinBounds3 5).const_mul (α : ℝ))

variable {a b c : ℕ → ℕ} (W : HeightEstimateModel R a b c)

theorem scaledLevelSum (hn : 0 < R.n) (hWithinBounds3 : 𝔭.withinBounds R) (hd : 0 < 𝔭.depth R) (hz : R.AdmissibleLogWidth z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.budget z) : W.toHeightModel.ForwardChain 𝔭 Set.univ ρ (chainIndex R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.budget z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.AdmissibleLogWidth (chainIndex R 𝔭 z α) := fun α hα =>
    admissible_of_div_J_limit (tendsto_scale_shift_div_J hWithinBounds3 hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.budget_mem_Ico.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.forwardStep_of_withinBounds hn hWithinBounds3 hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using eventually_le_of_div_J_limits (tendsto_log_add_mul_log_div_scale hWithinBounds3 1) (tendsto_scale_shift_div_J hWithinBounds3 hz _) (above (α + 1) hα)
    · simp only [chainIndex]
      push_cast
      ring
  · filter_upwards [RankDistanceEstimates.eventually_le_modulus hWithinBounds3, hWithinBounds3.1, tendsto_scale_atTop.eventually_ge_atTop 1] with i hm hu hIndexJ
    have e : chainIndex R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + chainIndex R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [chainIndex]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.convolveMatrix i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hIndexJ (by norm_num)

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.BlockLocalApproximation
