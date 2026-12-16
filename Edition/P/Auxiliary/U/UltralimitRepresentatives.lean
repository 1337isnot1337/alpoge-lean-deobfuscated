/- Reading edition
Proves uniqueness of the cone point represented by an admissible sequence. If arbitrarily
close points admit representatives of height below c + ε, diagonalization attains height ≤ c.
Cone truncation is 1-Lipschitz and fixes the level-a bounded-step set at thresholds ≥ a + 1.
-/

module

public import P.Auxiliary.U.UltralimitHeightAndConeOperations
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.F.FiltrationMapsAndTruncation

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.UltralimitRepresentation
open FiltrationApproximation
variable {R : GrowthScale} {S : AdmissibleModelData R} {x x' : S.ambientCone} {y y' : ℕ → S.A.M.F}

theorem represents_of_close (h : S.IsAdmissibleRep y x) (fin : ∀ i, S.A.isFiniteBasic (y' i)) {ρ : ℕ →
    ℕ} (component2 : ∀ i, LocalModels.IsIntegerStep (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (hDistZero : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.IsAdmissibleRep y' x ∧ S.ht y' ≤ c := by
  have diff : (fun i => (y i).firstMoment - (y' i).firstMoment) =O[(R.U : Filter ℕ)] fun i => dist (y i) (y' i) :=
    .of_bound' (.of_forall fun i => (Filtration2.abs_firstMoment_sub_le_dist (mass_eq_one S.A) _ _).trans (le_abs_self _))
  have mean : (fun i => (y' i).firstMoment) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    simpa using h.1.mean.sub (diff.trans_isLittleO (isLittleO_lambda_of_div_tendsto S hDistZero))
  have bound : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, eventually_pos_lam_sq_mul_J S] with i hi pos
    rwa [Real.norm_of_nonneg (S.d.D_nonneg (fin i)), Real.norm_of_nonneg pos.le, ← div_le_iff₀ pos]
  have adm : S.IsAdmissibleSeq y' := ⟨fin, ⟨ρ, component2, hρ⟩, mean, bound⟩
  exact ⟨h.of_uniform_approx adm hDistZero,
    le_of_forall_pos_le_add fun ε hε => le_of_tendsto (AdmissibleModelData.IsAdmissibleSeq.tendsto_height_and_nonneg adm).1 (height ε hε)⟩

theorem represents_unique (h : S.IsAdmissibleRep y x) (h' : S.IsAdmissibleRep y x') : x = x' :=
  eq_of_dist_eq_zero (tendsto_nhds_unique (h.tendsto_dist_ultraproduct h') (by simpa only [dist_self, zero_div] using
    tendsto_const_nhds))

theorem tendsto_dist_truncate2 (h : S.IsAdmissibleRep y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.boundedStepSet a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate2 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun ε hε => .of_forall fun i => hε.trans_le (by positivity), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨b, rep, hEvStep⟩, close, range⟩ := approx (ε / 2) (half_pos hε)
  filter_upwards [hEvStep, range, (h.tendsto_dist_ultraproduct rep).eventually_lt_const close] with i hb hn hi
  have tail := Filtration2.dist_truncate_le_two_mul (x := y i) (R := n i) (hb.of_le2 hn).bounded2
  have := div_le_div_of_nonneg_right tail (Nat.cast_nonneg (S.lam i))
  rw [mul_div_assoc] at this
  linarith

theorem exists_truncated_rep (h : S.IsAdmissibleRep y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.boundedStepSet a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.IsAdmissibleRep y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, LocalModels.IsIntegerStep (y' i) (n i) := by
  obtain ⟨ρ, hIntStep, -⟩ := h.1.range
  have hStepAtN := fun i => integer_step_truncate_nat (hIntStep i) (n i)
  have main := represents_of_close h (fun i => (h.1.fin i).truncate2 (n i)) hStepAtN hn (tendsto_dist_truncate2 h approx) (c := S.ht y)
    fun ε hε => by
      filter_upwards [(AdmissibleModelData.IsAdmissibleSeq.tendsto_height_and_nonneg h.1).1.eventually_le_const
          (lt_add_of_pos_right _ hε), eventually_pos_lam_sq_mul_J S]
        with i hi pos
      exact (div_le_div_of_nonneg_right (S.d.D_truncate_le (h.1.fin i) _) pos.le).trans hi
  exact ⟨_, main.1, main.2, hStepAtN⟩

variable (S) in
theorem lam_sq_is_big_o :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.eventualGrowthBound, eventually_one_le_J R] with i hi hJGeOne
  have square : R.J i ^ (1 / 10 : ℝ) = (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, square, Nat.cast_pow]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hi 2).trans (le_abs_self _)

theorem exists_rep_bounded_steps (hx : x ∈ S.admissibleLimitSet) (h : S.IsAdmissibleRep y x) :
    ∃ y', S.IsAdmissibleRep y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, LocalModels.IsIntegerStep (y' i) (S.lam i ^ 2) := by
  refine exists_truncated_rep h (lam_sq_is_big_o S) fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 hx.2 ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a, x', ha, close, ((tendsto_lambda_atTop S).eventually_ge_atTop a).mono fun i hi => Nat.ceil_le.2 ?_⟩
  rw [Nat.cast_pow, sq]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem exists_rep_ht_le_of_approx (h : S.IsAdmissibleRep y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.admissibleLimitSet, ∃ y', S.IsAdmissibleRep y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.IsAdmissibleRep y' x ∧ S.ht y' ≤ c := by
  have step : ∀ k : ℕ, ∃ w : ℕ → S.A.M.F, (∀ i, S.A.isFiniteBasic (w i) ∧ LocalModels.IsIntegerStep (w i) (S.lam i ^ 2)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (w i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
        S.d.D (w i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨x', hXSpec, y', rep, close, low⟩ := approx _ (Nat.one_div_pos_of_nat (n := k))
    obtain ⟨w, hwSpec, le, hIntStep⟩ := exists_rep_bounded_steps hXSpec rep
    exact ⟨w, fun i => ⟨hwSpec.1.fin i, hIntStep i⟩, ((h.tendsto_dist_ultraproduct hwSpec).eventually_lt_const close).and
      ((AdmissibleModelData.IsAdmissibleSeq.tendsto_height_and_nonneg hwSpec.1).1.eventually_lt_const (le.trans_lt low))⟩
  choose w good small using step
  obtain ⟨m, hm, diag⟩ := exists_nat_cutoff_of_le_atTop R.U R.hU _ small
  have hInvSuccTendstoZero : Tendsto (fun i => 1 / ((m i : ℝ) + 1)) (R.U : Filter ℕ) (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hm
  refine ⟨fun i => w (m i) i, represents_of_close h (fun i => (good _ i).1) (fun i => (good _ i).2) (lam_sq_is_big_o S)
    (squeeze_zero' (.of_forall fun i => by positivity) (diag.mono fun i hi => (hi _ le_rfl).1.le) hInvSuccTendstoZero)
    fun ε hε => ?_⟩
  filter_upwards [diag, hInvSuccTendstoZero.eventually_le_const hε] with i hi small
  linarith [(hi _ le_rfl).2]

variable (S) in
theorem lipschitz_truncation_limit (a : ℝ≥0) : LipschitzWith 1 (S.truncateCone a) :=
  (MetricUltralimit.exists_lipschitz_map _ 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose_spec.1

theorem truncation_limit_fixed {a : ℝ≥0} (h : S.IsAdmissibleRep y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate2 (a * S.lam i) = y i) : S.truncateCone a x = x := by
  obtain ⟨y', rep, -, close, -⟩ := h.truncate2 a
  refine represents_unique rep (h.of_uniform_approx rep.1 ?_)
  have bound := h.tendsto_scaled_norm.2.2.add (tendsto_div_lambda_of_bounded S (f := fun _ => 3) (.of_forall fun _ => le_rfl))
  rw [add_zero] at bound
  refine squeeze_zero' (.of_forall fun i => by positivity) (keep.mono fun i hi => ?_) bound
  have := close i
  rw [hi] at this
  rw [← add_div]
  exact div_le_div_of_nonneg_right ((dist_triangle_right _ _ (y i).centerByFirstMoment).trans (by linarith)) (Nat.cast_nonneg _)

theorem truncation_limit_fixed_of_le {a a' : ℝ≥0} (h : x ∈ S.boundedStepSet a) (ha : a + 1 ≤ a') : S.truncateCone a' x = x := by
  obtain ⟨y, rep, component2⟩ := h
  refine truncation_limit_fixed rep ?_
  filter_upwards [component2, eventually_one_le_lam S] with i hi h₁
  refine Filtration2.SupportedIn.truncate_eq_self (hi.bounded2.mono ?_)
  have h₂ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₃ := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 ha) (Nat.cast_nonneg (S.lam i))
  push_cast at h₃ ⊢
  linarith

end AuxiliaryTheory.GrowthScaleModels.UltralimitRepresentation
