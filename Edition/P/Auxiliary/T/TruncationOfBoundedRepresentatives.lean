/- Reading edition
Shows representatives approximated by bounded step sequences can be replaced by integer
step ones with no larger height, and that truncation maps are one Lipschitz and fix
represented points.
-/

module
public import P.Auxiliary.U.UltralimitConeRenamingAndTruncation
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.F.FiltrationOrderLimitsAndTruncationBounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UltralimitRepresentation
open FiltrationApproximation
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' : S.ambientCone} {y y' : ℕ → S.A.M.F}

theorem represents_of_close (h : S.DegreeCompatible y x) (fin : ∀ i, S.A.isFiniteBasic (y' i)) {ρ : ℕ → ℕ} (component2 : ∀ i, LocalModels.IsIntegerStep (y' i) (ρ i))
    (hρ : (fun i => (ρ i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (controlled_approx_of_same_point : Tendsto (fun i => dist (y i) (y' i) / S.lam i) (R.U : Filter ℕ) (𝓝 0)) {c : ℝ}
    (height : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), S.d.D (y' i) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ c + ε) :
    S.DegreeCompatible y' x ∧ S.ht y' ≤ c := by
  have mean : (fun i => (y' i).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
    refine IsBigO.trans_isLittleO (.of_bound' (.of_forall fun i => ?_))
      (h.1.mean.abs_left.add (isLittleO_lambda_of_div_tendsto S controlled_approx_of_same_point))
    have h₁ := abs_sub_abs_le_abs_sub (y' i).mean2 (y i).mean2
    have h₂ := Filtration2.abs_degree_sub_le_dist (mass_eq_one S.A) (y i) (y' i)
    rw [abs_sub_comm] at h₁
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_trans (by linarith) (le_abs_self _)
  have hIsBigO : (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
    refine .of_bound (c + 1) ?_
    filter_upwards [height 1 one_pos, eventually_pos_lam_sq_mul_J S] with i hi hs
    rw [Real.norm_of_nonneg (S.d.D_nonneg (fin i)), Real.norm_of_nonneg hs.le]
    exact (div_le_iff₀ hs).1 hi
  have adm : S.IsAdmissibleExtension y' := ⟨fin, ⟨ρ, component2, hρ⟩, mean, hIsBigO⟩
  exact ⟨h.of_uniform_approx adm controlled_approx_of_same_point, le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg adm).1 (height ε hε)⟩

theorem represents_unique (h : S.DegreeCompatible y x) (h' : S.DegreeCompatible y x') : x = x' := by
  obtain ⟨-, b, rfl⟩ := h
  obtain ⟨-, b', rfl⟩ := h'
  rfl

theorem tendsto_dist_truncate2 (h : S.DegreeCompatible y x) {n : ℕ → ℕ}
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.boundedStepSet a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    Tendsto (fun i => dist (y i) ((y i).truncate2 (n i)) / S.lam i) (R.U : Filter ℕ) (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le
    (div_nonneg dist_nonneg (Nat.cast_nonneg _)), fun ε hε => ?_⟩
  obtain ⟨a, x', ⟨z, hControl5, hz⟩, close, hn⟩ := approx (ε / 3) (by positivity)
  filter_upwards [(h.tendsto_dist_ultraproduct hControl5).eventually (gt_mem_nhds close), hz, hn] with i h₁ h₂ h₃
  have w : (z i).SupportedIn ((n i : ℝ≥0) : ℝ) :=
    h₂.bounded2.mono (by rw [NNReal.coe_natCast]; exact_mod_cast h₃)
  have two := Filtration2.dist_truncate_le_two_mul (x := y i) w
  calc _ ≤ 2 * (dist (y i) (z i) / S.lam i) := by
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right two (Nat.cast_nonneg _)
    _ < ε := by linarith

theorem exists_truncated_rep (h : S.DegreeCompatible y x) {n : ℕ → ℕ}
    (hn : (fun i => (n i : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ))
    (approx : ∀ ε > 0, ∃ a, ∃ x' ∈ S.boundedStepSet a, dist x x' < ε ∧
      ∀ᶠ i in (R.U : Filter ℕ), ⌈(a : ℝ) * S.lam i⌉₊ ≤ n i) :
    ∃ y', S.DegreeCompatible y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, LocalModels.IsIntegerStep (y' i) (n i) := by
  obtain ⟨ρ, component2, -⟩ := h.1.range
  have fin := fun i => (h.1.fin i).truncate2 (n i : ℝ≥0)
  have hPointwise := fun i => integer_step_truncate_nat (component2 i) (n i)
  have low : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ),
      S.d.D ((y i).truncate2 (n i)) / ((S.lam i : ℝ) ^ 2 * R.J i) ≤ S.ht y + ε := fun ε hε => by
    filter_upwards [(FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg (S := S) h.1).1.eventually
      (ge_mem_nhds (lt_add_of_pos_right _ hε)), eventually_pos_lam_sq_mul_J S] with i hi hs
    exact (div_le_div_of_nonneg_right (S.d.D_truncate_le (h.1.fin i) _) hs.le).trans hi
  obtain ⟨rep, le⟩ := represents_of_close h fin hPointwise hn (tendsto_dist_truncate2 h approx) low
  exact ⟨_, rep, le, hPointwise⟩

variable (S) in
theorem lam_sq_is_big_o :
    (fun i => ((S.lam i ^ 2 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine .of_bound' ?_
  filter_upwards [R.hU S.eventualGrowthBound, eventually_one_le_J R] with i hi hIndexJ
  have e : (R.J i ^ (1 / 20 : ℝ)) ^ 2 = R.J i ^ (1 / 10 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  rw [Real.norm_natCast, Nat.cast_pow, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), ← e]
  gcongr

theorem exists_rep_bounded_steps (hx : x ∈ S.ShiftChainCondition) (h : S.DegreeCompatible y x) :
    ∃ y', S.DegreeCompatible y' x ∧ S.ht y' ≤ S.ht y ∧ ∀ i, LocalModels.IsIntegerStep (y' i) (S.lam i ^ 2) := by
  obtain ⟨-, hxSpec⟩ := hx
  refine exists_truncated_rep h (n := fun i => S.lam i ^ 2) (lam_sq_is_big_o S) fun ε hε => ?_
  obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hxSpec ε hε
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hz
  refine ⟨a, z, ha, close, ?_⟩
  filter_upwards [(tendsto_lambda_atTop S).eventually_ge_atTop (a : ℝ)] with i hi
  refine Nat.ceil_le.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (S.lam i))]

private theorem exists_diagonal_eventually_ge {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop) {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ i in (U : Filter ℕ), P k i) :
    ∃ κ : ℕ → ℕ, ∀ K, ∀ᶠ i in (U : Filter ℕ), K ≤ κ i ∧ P (κ i) i := by
  classical
  refine ⟨fun i => Nat.findGreatest (fun K => ∀ j ≤ K, P j i) i, fun K => ?_⟩
  have all : ∀ᶠ i in (U : Filter ℕ), ∀ j ∈ {j | j ≤ K}, P j i :=
    (Set.finite_le_nat K).eventually_all.2 fun j _ => hP j
  filter_upwards [all, hU (eventually_ge_atTop K)] with i hi hKBound17
  exact ⟨Nat.le_findGreatest hKBound17 hi, Nat.findGreatest_spec (P := fun K => ∀ j ≤ K, P j i) hKBound17 hi _ le_rfl⟩

theorem exists_rep_ht_le_of_approx (h : S.DegreeCompatible y x) {c : ℝ}
    (approx : ∀ ε > 0, ∃ x' ∈ S.ShiftChainCondition, ∃ y', S.DegreeCompatible y' x' ∧ dist x x' < ε ∧ S.ht y' < c + ε) :
    ∃ y', S.DegreeCompatible y' x ∧ S.ht y' ≤ c := by
  have ε_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
  choose x' pairModel_property y'' rep close low using fun k => approx _ (ε_pos k)
  choose z hControl5 hz component2 using fun k => exists_rep_bounded_steps (pairModel_property k) (rep k)
  have good : ∀ k : ℕ, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z k i) / S.lam i < 1 / ((k : ℝ) + 1) ∧
      S.d.D (z k i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + 1 / ((k : ℝ) + 1) := fun k =>
    ((h.tendsto_dist_ultraproduct (hControl5 k)).eventually (gt_mem_nhds (close k))).and
      ((FinitePlace2.IsAdmissibleExtension.tendsto_height_and_nonneg (S := S) (hControl5 k).1).1.eventually (gt_mem_nhds ((hz k).trans_lt (low k))))
  obtain ⟨κ, hκ⟩ := exists_diagonal_eventually_ge R.hU good
  have small : ∀ ε > 0, ∀ᶠ i in (R.U : Filter ℕ), dist (y i) (z (κ i) i) / S.lam i < ε ∧
      S.d.D (z (κ i) i) / ((S.lam i : ℝ) ^ 2 * R.J i) < c + ε := fun ε hε => by
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    filter_upwards [hκ K] with i ⟨hi, h₁, h₂⟩
    have : 1 / ((κ i : ℝ) + 1) < ε := (Nat.one_div_le_one_div hi).trans_lt hK
    exact ⟨h₁.trans this, h₂.trans (by linarith)⟩
  exact ⟨_, represents_of_close h (fun i => (hControl5 (κ i)).1.fin i) (fun i => component2 (κ i) i) (lam_sq_is_big_o S)
    (tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (div_nonneg dist_nonneg (Nat.cast_nonneg _)),
      fun a ha => (small a ha).mono fun i hi => hi.1⟩) fun ε hε => (small ε hε).mono fun i hi => hi.2.le⟩

variable (S) in
theorem lipschitz_truncation_limit (a : ℝ≥0) : LipschitzWith 1 (S.truncateCone a) :=
  (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose_spec.1

theorem truncation_limit_fixed {a : ℝ≥0} (h : S.DegreeCompatible y x)
    (keep : ∀ᶠ i in (R.U : Filter ℕ), (y i).truncate2 (a * S.lam i) = y i) : S.truncateCone a x = x := by
  have centre := h.tendsto_scaled_norm.2.2
  obtain ⟨-, ⟨C, hC⟩, rfl⟩ := h
  have bdd : ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((y i).truncate2 (a * S.lam i)).center2 0 ≤ C := by
    refine ⟨C, hC.mono fun i hi => le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hi⟩
    simpa [FiltrationApproximation.centered_truncate_zero_bounded, Filtration2.truncation_zero] using (S.lipschitz_truncate a i).dist_le_mul (y i) 0
  have e : S.truncateCone a (MetricUltralimit.mk ⟨y, ⟨C, hC⟩⟩) = MetricUltralimit.mk ⟨_, bdd⟩ :=
    (MetricUltralimit.exists_hom_of_kernel_preserving _ 1 (S.lipschitz_truncate a) (S.centered_truncate_zero_bounded a)).choose_spec.2 _ _ fun _ => rfl
  refine e.trans (MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.2 (centre.congr' ?_))
  filter_upwards [keep] with i hi
  show dist (y i) (y i).center2 / S.lam i = |1 / (S.lam i : ℝ)| * dist ((y i).truncate2 (a * S.lam i)).center2 (y i)
  rw [hi, abs_inv_lambda_mul, dist_comm]

theorem truncation_limit_fixed_of_le {a a' : ℝ≥0} (h : x ∈ S.boundedStepSet a) (ha : a + 1 ≤ a') : S.truncateCone a' x = x := by
  obtain ⟨y, rep, hy⟩ := h
  refine truncation_limit_fixed rep ?_
  filter_upwards [hy, eventually_one_le_lam S] with i hi hl
  refine (hi.bounded2.mono ?_).truncate_eq_self
  have h₁ := Nat.ceil_lt_add_one (show 0 ≤ (a : ℝ) * S.lam i by positivity)
  have h₂ : (a : ℝ) + 1 ≤ a' := by exact_mod_cast ha
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) (S.lam i))
  push_cast
  nlinarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UltralimitRepresentation
