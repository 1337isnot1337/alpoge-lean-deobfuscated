/- Reading edition
Transfers smallness and approximate equality through scalars and sums, shows log(2J²P0)/J
tends to zero, bounds admissible primes by J¹¹, and expresses congruent perturbations
through difference quotients.
-/

module

public import P.Auxiliary.H.HeightModelWeightsAndGramDistances

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Density2
open GrowthScale

variable {R : GrowthScale} {τ : Type} [Fintype τ]

theorem imported_below_smul {Y : IntegerProcess} {N N' : ℕ → ℝ} (h : R.ImportedBelow Y N) {u : IntegerSequence}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.ImportedBelow (u • Y) N' := by
  refine IsInverseScaleError.mono' h (Eventually.of_forall fun _ => measureReal_nonneg) (hu.mono fun i hi => ?_)
  refine measureReal_mono fun ω (hω : N' i < _) => ?_
  simp only [smul_process_apply, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

theorem linear_form_error_isBigO_inv_J {Z : IntegerProcess} {V : τ → IntegerProcess} (l : ∀ i, Loc (Z i)) (l' : ∀ β i, Loc (V β i))
    (h : R.ApproxIndependent Z V) (β : τ) :
    R.IsInverseScaleError fun i =>
      totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, V β i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (V β i))) := by
  refine IsInverseScaleError.mono h (fun _ => total_variation_nonneg _ _) fun i => ?_
  have hV := measurable_local_family (l' · i)
  have key := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, fun α => V α i ω))
    ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map fun ω α => V α i ω)) (Prod.map id fun x : τ → ℤ => x β)
  rw [Measure.map_map Measurable.of_discrete ((measurable_of_local (l i)).prodMk hV),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete hV] at key
  exact key

theorem box_indep_add_small_smul {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ApproxIndependent Z V) (u : IntegerSequence) (β : τ)
    (hb : R.ImportedBelow (u • V β) fun i => Real.exp (z i) / R.J i) :
    R.BoxLaw (Z + u • V β) z ∧ R.ApproxIndependent (Z + u • V β) V :=
  box_indep_add_small_shift h l hi (fun i x => u i * x β) ⟨1, by simp only [one_mul]; exact hb⟩

theorem box_of_approx_eq {Z Z' : IntegerProcess} {z} (h : R.BoxLaw Z z) (l : ∀ i, Loc (Z' i))
    (e : R.ApproxEqualProcesses Z Z') : R.BoxLaw Z' z :=
  JointBoxLaw.of_close_laws h (fun _ => l) (close_laws_of_small_disagreement h.1 (fun _ => l) fun _ => e)

theorem approx_eq_add_left (V : IntegerProcess) {Z Z' : IntegerProcess} (e : R.ApproxEqualProcesses Z Z') : R.ApproxEqualProcesses (V + Z) (V + Z') := by
  simpa only [ApproxEqualProcesses, Pi.add_apply, ne_eq, add_right_inj] using e

theorem box_family_pair_swap {X Y : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) :
    R.JointBoxLaw ![Y, X] ![y, x] := by
  convert h.comp (Equiv.swap (0 : Fin 2) 1).toEmbedding using 1 <;>
    funext j <;> fin_cases j <;> rfl

theorem box_pair_of_indep_family {Z : IntegerProcess} {z} {V : τ → IntegerProcess} (h : R.BoxLaw Z z) (l : ∀ β i, Loc (V β i))
    (hi : R.ApproxIndependent Z V) (β : τ) {v} (hWitness : R.BoxLaw (V β) v) : R.JointBoxLaw ![Z, V β] ![z, v] := by
  have ho := JointBoxLaw.option hWitness h (hi.comp (h.1 ()) l fun (_ : Unit) _ x => x β)
  let e : Fin 2 ↪ Option Unit :=
    ⟨![none, some ()], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert ho.comp e using 1 <;> funext j <;> fin_cases j <;> rfl

theorem eventually_pow_mul_exp_le {u : IntegerSequence} (hu : ∀ i, 0 ≤ u i) {z : ℕ → ℕ → ℝ} {r : ℕ}
    (h : ∀ α < r, ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * u i * Real.exp (z (α + 1) i) ≤ Real.exp (z α i)) :
    ∀ᶠ i in (R.U : Filter ℕ), |((u ^ r) i : ℝ)| * Real.exp (z r i) ≤ Real.exp (z 0 i) := by
  have step : ∀ k ≤ r, ∀ᶠ i in (R.U : Filter ℕ),
      (u i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
    intro k
    induction k with
    | zero => exact fun _ => Eventually.of_forall fun _ => by simp
    | succ k ih =>
      intro hk
      filter_upwards [ih (by omega), h k (by omega), tendsto_scale_atTop.eventually_ge_atTop 1]
        with i a b hIndexJ
      have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
      have hx : (u i : ℝ) * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) :=
        (le_mul_of_one_le_left (by positivity) hIndexJ).trans (by simpa only [mul_assoc] using b)
      calc (u i : ℝ) ^ (k + 1) * Real.exp (z (k + 1) i)
          = (u i : ℝ) ^ k * ((u i : ℝ) * Real.exp (z (k + 1) i)) := by ring
        _ ≤ (u i : ℝ) ^ k * Real.exp (z k i) := by gcongr
        _ ≤ _ := a
  filter_upwards [step r le_rfl] with i hi
  have hu' : (0 : ℝ) ≤ u i := by exact_mod_cast hu i
  simpa [Pi.pow_apply, abs_pow, abs_of_nonneg hu'] using hi

theorem rank_multiplier_nonneg (𝔭 : Place2) (i : ℕ) : 0 ≤ 𝔭.convolveMatrix i := by
  cases 𝔭 <;> simp [Place2.convolveMatrix, constantLift]

noncomputable abbrev chainIndex (R : GrowthScale) (i : ℕ) : ℝ := Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem one_le_initial_power {i : ℕ} (hIndexJ : 1 ≤ R.J i) : (1 : ℝ) ≤ R.P₀ i :=
  (one_le_pow₀ hIndexJ).trans (Nat.le_ceil _)

theorem one_le_scale_shift_factor {i : ℕ} (hIndexJ : 1 ≤ R.J i) : 1 ≤ 2 * R.J i ^ 2 * R.P₀ i := by
  have h₁ := one_le_initial_power hIndexJ
  have h₂ : 1 ≤ R.J i ^ 2 := one_le_pow₀ hIndexJ
  nlinarith

theorem exp_scale_shift {i : ℕ} (hIndexJ : 1 ≤ R.J i) : Real.exp (chainIndex R i) = 2 * R.J i ^ 2 * R.P₀ i :=
  Real.exp_log (by linarith [one_le_scale_shift_factor hIndexJ])

theorem tendsto_scale_shift_div_J : Tendsto (fun i => chainIndex R i / R.J i) (R.U : Filter ℕ) (𝓝 0) := by
  have hLogLittleO := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_scale_atTop (R := R))).const_mul 13
  rw [mul_zero] at hLogLittleO
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLogLittleO ?_ ?_ <;>
    filter_upwards [tendsto_scale_atTop.eventually_ge_atTop 4] with i hIndexJ
  · exact div_nonneg (Real.log_nonneg (one_le_scale_shift_factor (by linarith))) (by linarith)
  have hP : (R.P₀ i : ℝ) ≤ 2 * R.J i ^ 10 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ R.J i ^ 10 by positivity)
    have := one_le_pow₀ (n := 10) (show 1 ≤ R.J i by linarith)
    unfold GrowthScale.P₀
    linarith
  have hle : chainIndex R i ≤ Real.log (R.J i ^ 13) := Real.log_le_log
    (by linarith [one_le_scale_shift_factor (R := R) (i := i) (by linarith)])
    (by nlinarith [pow_pos (show 0 < R.J i by linarith) 12])
  rw [Real.log_pow] at hle
  simp only [Function.comp_apply, id, mul_div_assoc']
  exact div_le_div_of_nonneg_right (by exact_mod_cast hle) (by linarith)

theorem scale_add_nat_mul_shift {z : ℕ → ℝ} (h : R.AdmissibleLogWidth z) (k : ℕ) :
    R.AdmissibleLogWidth fun i => z i + k * chainIndex R i := by
  obtain ⟨h0, c, hc, h1⟩ := h
  have ht := (tendsto_scale_shift_div_J (R := R)).const_mul (k : ℝ)
  rw [mul_zero] at ht
  refine ⟨?_, (c + 2) / 2, by linarith, ?_⟩ <;>
    filter_upwards [h0, h1, tendsto_scale_atTop.eventually_ge_atTop 1,
      ht.eventually (gt_mem_nhds (show (0 : ℝ) < (2 - c) / 2 by linarith))] with i a b hIndexJ d
  · have := Real.log_nonneg (one_le_scale_shift_factor hIndexJ)
    nlinarith
  rw [← mul_div_assoc, div_lt_iff₀ (by linarith)] at d
  nlinarith

variable {P : ℕ → ℕ}

private theorem prime_le_J_pow_eleven {i p : ℕ} (hp : p ∈ R.joinShiftedUnit i) (hIndexJ : 2 ≤ R.J i) :
    (p : ℝ) ≤ R.J i ^ 11 := by
  nlinarith [(R.mem_coefficient_window_iff hp (by linarith)).2.2.1, pow_pos (show 0 < R.J i by linarith) 10]

theorem withinBounds_fin_of_eventually (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) : (Place2.fin P).withinBounds R := by
  refine ⟨hP.mono fun i hi => (Finset.mem_filter.1 hi).2.two_le, ⟨11, ?_⟩, fun _ h => by cases h⟩
  filter_upwards [hP, tendsto_scale_atTop.eventually_ge_atTop 2] with i hi hIndexJ
  rw [show (11 : ℝ) * R.J i = ((11 : ℕ) : ℝ) * R.J i by norm_num, Real.exp_nat_mul]
  simp only [constantLift, Place2.u, Int.cast_natCast, Nat.abs_cast]
  exact (prime_le_J_pow_eleven hi hIndexJ).trans (pow_le_pow_left₀ (by linarith)
    (by linarith [Real.add_one_le_exp (R.J i)]) 11)

theorem eventually_prime_pow_exp_bounds (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.joinShiftedUnit i) {z : ℕ → ℝ}
    (hz : R.AdmissibleLogWidth z) (r : ℕ) :
    ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ P i ^ r ∧ R.J i * (P i ^ r : ℕ) ≤ Real.exp (z i) := by
  filter_upwards [hP, hz.1, tendsto_scale_atTop.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp tendsto_scale_atTop).eventually_ge_atTop ((11 * r + 1 : ℕ) : ℝ)]
    with i hi hBelowFind hIndexJ (hL : _ ≤ Real.log (R.J i))
  refine ⟨Nat.one_le_pow _ _ (Finset.mem_filter.1 hi).2.pos, ?_⟩
  calc R.J i * ((P i ^ r : ℕ) : ℝ) ≤ R.J i * (R.J i ^ 11) ^ r := by
        push_cast; gcongr; exact prime_le_J_pow_eleven hi hIndexJ
    _ = Real.exp ((11 * r + 1 : ℕ) * Real.log (R.J i)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by linarith)]; ring
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 (by
        nlinarith [show R.logSquaredScale i = Real.log (R.J i) ^ 2 from rfl,
          Real.log_nonneg (by linarith : (1 : ℝ) ≤ R.J i)])

def differenceQuotient (Q : ℕ → ℕ) (X X₂ : IntegerProcess) : IntegerProcess := fun i ω => (X₂ i ω - X i ω) / Q i

theorem loc_difference_quotient (Q : ℕ → ℕ) {X X₂ : IntegerProcess} (l : ∀ i, Loc (X i)) (l₂ : ∀ i, Loc (X₂ i)) (i : ℕ) :
    Loc (differenceQuotient Q X X₂ i) :=
  ((l₂ i).pair2 (l i)).comp fun p => (p.1 - p.2) / (Q i : ℤ)

theorem approx_eq_add_mul_quotient {Q : ℕ → ℕ} {X X₂ : IntegerProcess} (h : R.CompatibleOrder Q X X₂) :
    R.ApproxEqualProcesses X₂ (X + constantLift Q • differenceQuotient Q X X₂) := by
  refine IsInverseScaleError.mono h (fun _ => measureReal_nonneg) fun i => measureReal_mono fun ω hω => ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  intro hc
  apply hω
  simp only [Pi.add_apply, smul_process_apply, differenceQuotient, constantLift, Int.mul_ediv_cancel' hc.dvd]
  ring

theorem difference_quotient_imported_below (Q : ℕ → ℕ) {X X₂ : IntegerProcess} {z} (h : R.BoxLaw X z) (h₂ : R.BoxLaw X₂ z)
    {N : ℕ → ℝ} (hN : ∀ᶠ i in (R.U : Filter ℕ), 2 * Real.exp (z i) ≤ N i) :
    R.ImportedBelow (differenceQuotient Q X X₂) N := by
  refine IsInverseScaleError.mono' (h.le_ack_five_factorial_add.add h₂.le_ack_five_factorial_add) (Eventually.of_forall fun _ => measureReal_nonneg)
    (hN.mono fun i hi => (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _))
  have hq : |differenceQuotient Q X X₂ i ω| ≤ |X₂ i ω| + |X i ω| :=
    (Int.abs_ediv_le_abs _ _).trans (abs_sub _ _)
  have hq' : |(differenceQuotient Q X X₂ i ω : ℝ)| ≤ |(X₂ i ω : ℝ)| + |(X i ω : ℝ)| := by exact_mod_cast hq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [hc.1, hc.2]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Density2
