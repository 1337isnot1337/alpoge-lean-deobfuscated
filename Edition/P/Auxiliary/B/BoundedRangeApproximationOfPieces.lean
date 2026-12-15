/- Reading edition
Defines approximation by bounded range filtrations at scale and shows represented
sequences have it, then proves centered middle and shifted outer pieces of representing
sequences again represent points.
-/

module

public import P.Auxiliary.C.CenteredMidAndShiftedOuterPieces
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
open MetricCone Filtration2 FinitePlace2
variable {R : GrowthScale} {S : FinitePlace2 R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def Preliminaries3 (S : FinitePlace2 R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.SupportedIn (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem bounded_range_of_degree_compatible (h : S.DegreeCompatible y x.1) : Preliminaries3 S y := by
  intro ε hε
  obtain ⟨x', hx', hd⟩ := Metric.mem_closure_iff.1 x.2.2 ε hε
  obtain ⟨a, y', h', hImageEq⟩ := Set.mem_iUnion.1 hx'
  have hlim := (FinitePlace2.DegreeCompatible.tendsto_dist_ultraproduct h h').eventually (gt_mem_nhds hd)
  refine ⟨a + 1, ?_⟩
  filter_upwards [hlim, hImageEq, FiltrationApproximation.eventually_one_le_lam S] with i hi hl h1
  refine ⟨y' i, hl.bounded2.mono ?_, ?_⟩
  · have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ a * S.lam i by positivity)
    push_cast
    nlinarith
  · rw [div_lt_iff₀ (by linarith)] at hi
    exact hi.le

theorem exists_point_of_approx (h : S.IsAdmissibleExtension y) (ht : Preliminaries3 S y) : ∃ x : S.X, S.DegreeCompatible y x.1 := by
  obtain ⟨c, hc⟩ := ht 1 one_pos
  obtain ⟨x, hx⟩ := FinitePlace2.IsAdmissibleExtension.exists_measurable_rep h ⟨(c : ℝ) + 1, by
    filter_upwards [hc] with i ⟨v, hWitness, hd⟩
    have e : MetricCone.norm2 (y i) ≤ dist (y i) v + MetricCone.norm2 v := dist_triangle _ _ _
    have := hWitness.norm_le_of_boundedBy (by positivity) (FiltrationApproximation.mass_eq_one S.A).le
    nlinarith⟩
  refine ⟨(⟨x, FinitePlace2.DegreeCompatible.pairModel_property hx fun ε hε => ?_⟩ : S.ShiftChainCondition), hx⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (by positivity)
  refine ⟨c, ?_⟩
  filter_upwards [hc] with i ⟨v, hWitness, hd⟩
  have := dist_truncate_le_two_mul2 (r := c * (S.lam i : ℝ≥0)) (by push_cast; exact hWitness) (y i)
  linarith

theorem degree_compatible_unique (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y x'.1) : x = x' := by
  obtain ⟨-, p, hp⟩ := h
  obtain ⟨-, p', hp'⟩ := h'
  exact Subtype.ext (hp.trans hp'.symm)

theorem tendsto_centered_dist_smul (h : S.DegreeCompatible y x.1) (h' : S.DegreeCompatible y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).center2 (t • (y' i).center2) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := by
  obtain ⟨z, hz, -, hd, -⟩ := h'.smul t
  have e₀ : Tendsto (fun i => dist (y i) (z i) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (dist x (t • x'))) := h.tendsto_dist_ultraproduct hz
  have e₃ : Tendsto (fun i => (2 : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 0) :=
    FiltrationApproximation.tendsto_div_lambda_of_bounded S (c := 2) (Eventually.of_forall fun _ => by norm_num)
  have e : Tendsto (fun i => (dist (y i) (y i).center2 + t * dist (y' i) (y' i).center2 + 2) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    have := (h.tendsto_scaled_norm.2.2.add (h'.tendsto_scaled_norm.2.2.const_mul (t : ℝ))).add e₃
    simp only [mul_zero, add_zero] at this
    refine this.congr fun i => ?_
    ring
  have key : ∀ i, |dist (y i).center2 (t • (y' i).center2) - dist (y i) (z i)| ≤
      dist (y i) (y i).center2 + t * dist (y' i) (y' i).center2 + 2 := fun i => by
    have h₁ := dist_dist_dist_le (y i).center2 (t • (y' i).center2) (y i) (z i)
    have h₂ := dist_triangle (t • (y' i).center2) (t • y' i) (z i)
    rw [MetricCone.dist_smul_smul2, dist_comm (y' i).center2] at h₂
    rw [Real.dist_eq] at h₁
    linarith [hd i, dist_comm (y i).center2 (y i), dist_comm (y' i).center2 (y' i),
      dist_comm (t • y' i) (z i)]
  have d : Tendsto (fun i => (dist (y i).center2 (t • (y' i).center2) - dist (y i) (z i)) / S.lam i)
      (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) e
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (key i) (Nat.cast_nonneg _)
  simpa [sub_div] using e₀.add d

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem interval_length_isBigO (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine (Asymptotics.IsBigO.of_bound (c : ℝ) (hk.mono fun i hi => ?_)).trans
    (FiltrationApproximation.lambda_isBigO_J_tenth S)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  push_cast
  exact hi

private theorem degree_is_big_o_of_le (h : S.IsAdmissibleExtension y) (fin : ∀ i, S.A.isFiniteBasic (y' i))
    (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i := by
  refine (Asymptotics.isBigO_of_le _ fun i => ?_).trans h.height
  rw [Real.norm_of_nonneg (S.d.D_nonneg (fin i)), Real.norm_of_nonneg (S.d.D_nonneg (h.fin i))]
  exact le i

private theorem centeredMid_mean_isLittleO (y : ℕ → S.A.M.F) :
    (fun i => (centeredMid (a i) (k i) (y i)).mean2) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) := by
  refine FiltrationApproximation.isLittleO_lambda_of_div_tendsto S (FiltrationApproximation.tendsto_div_lambda_of_bounded S (c := 1)
    (Eventually.of_forall fun i => ?_))
  exact abs_firstMoment_centeredMid_le_one _ _ _ (FiltrationApproximation.mass_eq_one S.A)

theorem exists_centeredMid_representative (h : S.IsAdmissibleExtension y)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ heightIdx : S.X, S.DegreeCompatible (fun i => centeredMid (a i) (k i) (y i)) heightIdx.1 := by
  have hm := FiltrationApproximation.mass_eq_one S.A
  obtain ⟨ρ, hρ, -⟩ := h.range
  have fin := fun i => isFiniteBasic_centeredMid (S := S) (a i) (k i) (h.fin i)
  refine exists_point_of_approx ⟨fin, ⟨fun i => 2 * k i + 1, fun i => isIntegerStep_centeredMid _ _ hm (hρ i),
    interval_length_isBigO hk⟩, centeredMid_mean_isLittleO y, degree_is_big_o_of_le h fin fun i => ?_⟩ fun ε hε => ?_
  · have := degree_split_additive (S := S) (a i) (k i) (hρ i)
    have := S.d.D_nonneg (isFiniteBasic_shiftedOuter (S := S) (a i) (k i) (h.fin i))
    linarith
  · refine ⟨c, hk.mono fun i hi => ⟨centeredMid (a i) (k i) (y i),
      (centeredMid_bounded (a i) (k i) (y i) hm).mono ?_, ?_⟩⟩
    · push_cast at hi ⊢
      linarith
    · rw [dist_self]
      exact mul_nonneg hε.le (by positivity)

theorem exists_remainder_representative (h : S.DegreeCompatible y x.1)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ boxIndex2 : S.X, S.DegreeCompatible (fun i => shiftedOuter (a i) (k i) (y i)) boxIndex2.1 := by
  have hm := FiltrationApproximation.mass_eq_one S.A
  obtain ⟨ρ, hρ, hRhoRange⟩ := h.1.range
  have fin := fun i => isFiniteBasic_shiftedOuter (S := S) (a i) (k i) (h.1.fin i)
  refine exists_point_of_approx ⟨fin, ⟨fun i => ρ i + (2 * k i + 1), fun i => isIntegerStep_shiftedOuter _ _ hm (hρ i),
    (hRhoRange.add (interval_length_isBigO hk)).congr_left fun i => by push_cast; ring⟩,
    (h.1.mean.sub (centeredMid_mean_isLittleO (a := a) (k := k) y)).congr_left fun i => ?_,
    degree_is_big_o_of_le h.1 fin fun i => ?_⟩
    fun ε hε => ?_
  · have := degree_box (shiftedOuter (a i) (k i) (y i)) (centeredMid (a i) (k i) (y i))
    rw [outer_box_centered_eq] at this
    linarith
  · have := degree_split_additive (S := S) (a i) (k i) (hρ i)
    have := S.d.D_nonneg (isFiniteBasic_centeredMid (S := S) (a i) (k i) (h.1.fin i))
    linarith
  · obtain ⟨c', hc'⟩ := bounded_range_of_degree_compatible h ε hε
    refine ⟨c' + c, (hc'.and hk).mono fun i ⟨⟨v, hWitness, hd⟩, hi⟩ => ?_⟩
    obtain ⟨w, hw, hWSpec⟩ := exists_bounded_near_shiftedOuter (a i) (k i) (y i) hm hWitness
    refine ⟨w, hw.mono ?_, hWSpec.trans hd⟩
    push_cast at hi ⊢
    linarith

theorem centeredMid_height_le_basePairing (h : S.DegreeCompatible y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ heightIdx : S.X, S.DegreeCompatible (fun i => centeredMid (a i) (k i) (y i)) heightIdx.1 ∧
      ∀ z, S.exists_geometric_base_change.Top (P₀ R) z → S.basePairing x z = S.D x →
      S.ht (fun i => centeredMid (a i) (k i) (y i)) ≤ S.basePairing heightIdx z := by
  obtain ⟨heightIdx, hm⟩ := exists_centeredMid_representative (a := a) h.1 hk
  obtain ⟨boxIndex2, hr⟩ := exists_remainder_representative (a := a) h hk
  have hc : ∀ᶠ i in (R.U : Filter ℕ), StepsComparable (shiftedOuter (a i) (k i) (y i)) (centeredMid (a i) (k i) (y i)) :=
    Eventually.of_forall fun i => outer_centered_comparable _ _ _
  have hRecombineEqY : (fun i => shiftedOuter (a i) (k i) (y i) ⊞₂ centeredMid (a i) (k i) (y i)) = y :=
    funext fun i => outer_box_centered_eq _ _ _
  have hx : GramCone.box boxIndex2 heightIdx = x := by
    have hs := (hr.box hm).1
    rw [hRecombineEqY] at hs
    exact degree_compatible_unique hs h
  refine ⟨heightIdx, hm, fun z hz hb => ?_⟩
  have hRecombinedSpec := hr.height_box_eq_add_of_comparable hm hc
  rw [hRecombineEqY] at hRecombinedSpec
  have hLeAux := hr.basePairing_box_add_of_comparable hm hc z
  rw [hx] at hLeAux
  have h₁ : S.basePairing boxIndex2 z ≤ S.D boxIndex2 := hz boxIndex2
  have h₂ := S.D_le_ht hr
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.UnitIntervalModel
