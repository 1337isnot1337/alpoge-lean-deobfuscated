/- Reading edition
Bounds the mismatch between floor-rounded cell decompositions and shifted grids, using
disjoint measurable mismatch sets and vanishing tail probabilities to approximate graded
jet evaluations within any ε.
-/

module

public import P.PrimeCoordinates.C.CellDecompositionAgreementOnSubmodule
public import P.PrimeCoordinates.C.ClippedFloorGradingRepresentations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
open Set
private def floorMismatchSet (J i : ℕ) : Set (ℝ × ℝ) :=
  {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}
private theorem measurable_set_floor_mismatch (J i : ℕ) : MeasurableSet (floorMismatchSet J i) := by
  have fl : Measurable fun q : ℝ × ℝ => ((⌊(J : ℝ) * (q.1 - q.2)⌋ : ℤ) : ℝ) :=
    (measurable_of_countable _).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl
private theorem exists_integer_of_floor_mismatch {J i : ℕ} (hIndexJ : 0 < J) {q : ℝ × ℝ} (h : q ∈ floorMismatchSet J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hIndexJ
  set d := (J : ℝ) * (q.1 - q.2)
  have hShiftDiffEqFractDiv : q.1 + (i - ⌊d⌋) / J - (q.2 + i / J) = (d - ⌊d⌋) / J := by
    simp only [d]; field_simp; ring
  have g₀ : 0 ≤ (d - ⌊d⌋) / J := div_nonneg (sub_nonneg.2 (Int.floor_le d)) hJ'.le
  have g₁ : (d - ⌊d⌋) / J < 1 / J :=
    div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one d]) hJ'
  set k := ⌊q.1 + (i - ⌊d⌋) / J⌋
  have up : ⌊q.2 + i / J⌋ < k :=
    lt_of_le_of_ne (Int.floor_mono (by linarith)) (Ne.symm h)
  have lo : q.2 + i / J < k := Int.floor_lt.1 up
  have hi : (k : ℝ) < q.2 + i / J + 1 / J := by linarith [Int.floor_le (q.1 + (i - ⌊d⌋) / J)]
  have e₁ : (J : ℝ) * (i / J) = i := mul_div_cancel₀ _ hJ'.ne'
  have e₂ : (J : ℝ) * (1 / J) = 1 := mul_one_div_cancel hJ'.ne'
  refine ⟨k, ?_, ?_⟩ <;> push_cast <;>
    nlinarith [mul_lt_mul_of_pos_left lo hJ', mul_lt_mul_of_pos_left hi hJ']
private theorem pairwise_disjoint_floor_mismatch {J : ℕ} :
    Pairwise (Function.onFun Disjoint fun i : Fin J => floorMismatchSet J i) := by
  intro i i' ne
  refine Set.disjoint_left.2 fun q h h' => ne ?_
  obtain ⟨k, hk, hk'⟩ := exists_integer_of_floor_mismatch i.pos h
  obtain ⟨l, hl, hl'⟩ := exists_integer_of_floor_mismatch i.pos h'
  push_cast at hk hk' hl hl'
  have a := Int.cast_lt.1 (show ((J * k - i : ℤ) : ℝ) < ((J * l - i' + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have b := Int.cast_lt.1 (show ((J * l - i' : ℤ) : ℝ) < ((J * k - i + 1 : ℤ) : ℝ) by
    push_cast; linarith)
  have hi := And.intro i.2 i'.2
  rcases lt_trichotomy k l with kl | rfl | hIgnore
  · nlinarith
  · exact Fin.ext (by omega)
  · nlinarith
private theorem clamped_floor_eq_of_no_mismatch {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q)
    (hR' : (R' : ℝ) = 2 * J * R) (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1)
    (h : (Q * a, Q * -b) ∉ floorMismatchSet J i) {m : ℤ} (hm : m = clippedFloor2 R' (Q * J * (a + b) + 0)) :
    clippedFloor2 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      clippedFloor2 R (Q * -b + (i : ℕ) / J) := by
  have hIndexJ : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  obtain ⟨a₁, a₂⟩ := abs_le.1 ha
  obtain ⟨b₁, b₂⟩ := abs_le.1 hb
  have hQNonneg : (0 : ℝ) ≤ Q := by linarith
  have pa := And.intro (mul_nonneg hQNonneg (sub_nonneg.2 a₂)) (mul_nonneg hQNonneg (sub_nonneg.2 a₁))
  have pb := And.intro (mul_nonneg hQNonneg (sub_nonneg.2 b₂)) (mul_nonneg hQNonneg (sub_nonneg.2 b₁))
  have hm' : m = ⌊Q * J * (a + b)⌋ := by
    rw [hm, add_zero, clipped_floor_eq_floor]; rw [hR', hR, abs_le]
    constructor <;> nlinarith [mul_nonneg pa.1 hIndexJ.le, mul_nonneg pb.1 hIndexJ.le,
      mul_nonneg pa.2 hIndexJ.le, mul_nonneg pb.2 hIndexJ.le]
  set y := (((i : ℕ) : ℝ) - m) / J
  have y₀ := And.intro (Int.fract_nonneg y) (Int.fract_lt_one y)
  have i₀ := And.intro (by positivity : (0 : ℝ) ≤ ((i : ℕ) : ℝ) / J)
    ((div_lt_one hIndexJ).2 (by exact_mod_cast i.2) : ((i : ℕ) : ℝ) / J < 1)
  rw [clipped_floor_eq_floor (abs_le.2 ⟨by nlinarith [pa.2, y₀.1], by nlinarith [pa.1, y₀.2]⟩),
    clipped_floor_eq_floor (abs_le.2 ⟨by nlinarith [pb.1, i₀.1], by nlinarith [pb.2, i₀.2]⟩),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor]
  simp only [floorMismatchSet, mem_ofPred_eq, not_not] at h
  rwa [show (J : ℝ) * (Q * a - Q * -b) = Q * J * (a + b) by ring, ← hm'] at h
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] {Λ : FrobeniusData K}
  {α α' β β' : M.F}
omit [Infinite K] in
theorem CompatibleOppositePairs2.box_opposite_pairs_compatible (H : CompatibleOppositePairs2 α α' β β') : Filtration2.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') ∧
    Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') α ∧ Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') α' := by
  obtain ⟨hFirstPairing, hSecondPairing⟩ := H.hOpposite7.compatible_pairs_swap H.second_opposite H.eval_pairing_cancels.1 H.eval_pairing_cancels.2
  have par := fun z hz => (H.hOpposite7.compatible_iff_inner_add_eq_zero z).1 hz
  obtain ⟨o, sum⟩ := MetricCone.box_opposite_pairs_compatible H.hOpposite7 H.second_opposite (par _ hFirstPairing) (par _ hSecondPairing)
  refine ⟨o, (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 (sum _ (par _ hFirstPairing) ?_),
    (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 (sum _ (par _ hSecondPairing) ?_)⟩
  exacts [(H.second_opposite.compatible_iff_inner_add_eq_zero _).1 H.second_opposite.compatible_left, (H.second_opposite.compatible_iff_inner_add_eq_zero _).1 H.second_opposite.compatible_right]
omit [Infinite K] in
theorem CompatibleOppositePairs2.cancels_on_steps_of_discretization (H : CompatibleOppositePairs2 α α' β β') {κ θ R e}
    (he : IsRoundedCell (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    Filtration2.CancelsOnSteps e.z e.z' (primePowerCell p H.second_opposite j τ ϱ).z ∧ Filtration2.CancelsOnSteps e.z e.z' (primePowerCell p H.second_opposite j τ ϱ).z' := by
  obtain ⟨o, k, k'⟩ := H.box_opposite_pairs_compatible
  obtain ⟨c, c'⟩ := (primePowerCell_spec p H.second_opposite j τ ϱ).cancels_cell_of_cancels o k k'
  exact ⟨he.eval_pairing_cancels c, he.eval_pairing_cancels c'⟩
section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Filtration2.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}
private def largeValueSet (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω :=
  {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}
private theorem measurable_set_tail_union (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) :
    MeasurableSet (largeValueSet a b ϱ) :=
  (measurableSet_lt measurable_const ha.abs).union (measurableSet_lt measurable_const hb.abs)
private theorem measure_tail_union_tendsto_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (largeValueSet a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (largeValueSet a b) := fun m n hmn ω hω => by
    have : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    simp only [largeValueSet, mem_union, mem_ofPred_eq] at hω ⊢
    exact hω.imp (by intro; linarith) (by intro; linarith)
  have empty : ⋂ ϱ, largeValueSet a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_gt (|a ω| + |b ω| + 1)
    have := mem_iInter.1 hω n
    simp only [largeValueSet, mem_union, mem_ofPred_eq] at this
    rcases this with h | h <;> linarith [abs_nonneg (a ω), abs_nonneg (b ω)]
  have lim := tendsto_measure_iInter_atTop (μ := ν)
    (fun n => (measurable_set_tail_union ha hb n).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [empty, measure_empty] at lim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim
  rwa [ENNReal.toReal_zero] at this
private theorem jet_step_dist_le_exception_measure (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β')
    (ξ : ProjectiveFiltration Λ M) (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K) {J : ℕ}
    (ϱ j : ℕ) (i : Fin J) {e c : LocalModels.CellDecomposition M}
    (he : IsRoundedCell (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : GluedAlongPieces e c fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    ValuedLattice.dist2 ((ξ.gradedJetSpace j s c).step t) ((ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (largeValueSet a b ϱ ∪
        (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' floorMismatchSet J i) := by
  set cs := fun m : ℤ => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  set k : ℤ → ℤ := fun m => if m ∈ pieceRange e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  have hNatAbsLeSup : ∀ m, (k m).natAbs ≤ (pieceRange e).sup fun m => (k m).natAbs := fun m => by
    by_cases hm : m ∈ pieceRange e
    exacts [Finset.le_sup (f := fun m => (k m).natAbs) hm, by simp [k, hm]]
  have hFractAtShift := fun m : ℤ => H.cancels_on_steps_of_discretization (p := p) he j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ
  obtain ⟨c', hc'⟩ := exists_glued_cell e (fun m => shiftCell (cs m) (k m))
    (fun m => add_le_add (primePowerCell_spec p H.second_opposite j _ ϱ).range.le (hNatAbsLeSup m))
    fun m => shiftCell_cancels (hFractAtShift m) _
  rw [← gradedJet_eq_of_shift j s hc hc' ξ (fun t => he.eval_pairing_cancels (hξ t)) hFractAtShift]
  have hIndexMem : ∀ x, clippedFloor2 (2 * J * (ϱ * p ^ j)) x ∈ pieceRange e := fun x => by
    rw [pieceRange, he.range]; exact clipped_floor_mem_Icc _ x
  have lv := hc'.grading_rep (he.grading_rep (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb'))
    (fun ω => hIndexMem _) fun m => ((primePowerCell_spec p H.second_opposite j _ ϱ).grading_rep ha ha').shift (k m)
  have hIntervalEstimate := (primePowerCell_spec p hβ j ((i : ℕ) / J) ϱ).grading_rep hb' (by simpa only [neg_neg] using hb)
  refine lv.dist_jet_step_le_of_agree_off hIntervalEstimate ((measurable_set_tail_union (Φ.measurable_coe_real ha) (Φ.measurable_coe_real hb) ϱ).union
    ((measurable_set_floor_mismatch J i).preimage (by have := Φ.measurable_coe_real ha; have := Φ.measurable_coe_real hb; fun_prop)))
    (fun ω hω => ?_) ξ j s t
  simp only [largeValueSet, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, hIndexMem, ite_true]; push_cast
  exact clamped_floor_eq_of_no_mismatch (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; ring)
    (by push_cast; ring) i hω.1.1 hω.1.2 hω.2 rfl
end Flat
private theorem sqrt_four_mul_le_div_add {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  have e : x / τ * τ = x := div_mul_cancel₀ x hτ.ne'
  exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_nonneg (x / τ - τ)]⟩
theorem exists_average_jet_dist_le (hM : M.mass2 = 1) (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β)
    (ξ : ProjectiveFiltration Λ M) (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ constC2 J : ℕ, 0 < J ∧ ∀ ϱ ≥ constC2, ∀ j, ∃ (e : LocalModels.CellDecomposition M) (c : Fin J → LocalModels.CellDecomposition M) (κ : ℝ≥0)
      (R : ℕ), κ ≠ 0 ∧ IsRoundedCell (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, GluedAlongPieces e (c i) fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetSpace j s (c i)) (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have comm : Filtration2.CompatibleOppositePairs (fun i : Bool => cond i α β) fun i => cond i α' β' := by
    refine ⟨fun i => by cases i; exacts [H.hOpposite7, H.second_opposite], fun i i' => ?_⟩
    cases i <;> cases i'
    exacts [⟨H.hOpposite7.compatible_left, H.hOpposite7.compatible_right⟩,
      H.hOpposite7.compatible_pairs_swap H.second_opposite H.eval_pairing_cancels.1 H.eval_pairing_cancels.2, H.eval_pairing_cancels,
      ⟨H.second_opposite.compatible_left, H.second_opposite.compatible_right⟩]
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_flat_rep_neg
  obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := And.intro (rep true) (rep false)
  obtain ⟨A, hA⟩ := ((Filtration2.tendsto_dist_truncate ξ).eventually_le_const
    (by positivity : 0 < ε / 4)).exists
  set τ := ε / 12 / (A + 1)
  have hτ : 0 < τ := by positivity
  have hATauLeEpsTwelfth : A * τ ≤ ε / 12 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨J, hIndexJ⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hIndexJ
  obtain ⟨constC2, hEventuallyBound⟩ := eventually_atTop.1 ((measure_tail_union_tendsto_zero (ν := ν) (Φ.measurable_coe_real ha)
    (Φ.measurable_coe_real hb)).eventually_le_const (by positivity : 0 < τ ^ 2))
  refine ⟨constC2, J, Nat.cast_pos.1 hJ₀, fun ϱ hRhoGe j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 := mul_ne_zero
    (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_roundedCell H.box_opposite_pairs_compatible.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_glued_cell e
    (fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ)
    (fun m => (primePowerCell_spec p H.second_opposite j _ ϱ).range.le) fun m => H.cancels_on_steps_of_discretization he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  set B := fun i : Fin J => (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹'
    floorMismatchSet J i
  have hBMeasurable : ∀ i, MeasurableSet (B i) := fun i =>
    (measurable_set_floor_mismatch J i).preimage (by have := Φ.measurable_coe_real ha; have := Φ.measurable_coe_real hb; fun_prop)
  have total : ∑ i, ν.real (B i) ≤ 1 := by
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hBMeasurable i) fun i _ i' _ ne => (pairwise_disjoint_floor_mismatch ne).preimage _
    rwa [Φ.real_univ_eq_rank, show mass2 (M.Sub Unit) = 1 from hM] at this
  have hDistAtIndex : ∀ i, dist (ξ.gradedJetSpace j s (c i)) (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have d := Filtration2.dist_le_truncation_errors (jet_step_dist_le_exception_measure H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [Filtration2.dist_truncate_eq_of_measure_eq (ξ.distribution_gradedJetSpace j s _), Filtration2.dist_truncate_eq_of_measure_eq (ξ.distribution_gradedJetSpace j s _),
      NNReal.coe_natCast] at d
    have sh : ν.real (largeValueSet (f true) (f false) ϱ ∪ B i) ≤ τ ^ 2 + ν.real (B i) :=
      (measureReal_union_le _ _).trans (add_le_add_left (hEventuallyBound ϱ hRhoGe) _)
    have r := (sqrt_four_mul_le_div_add measureReal_nonneg hτ).trans (add_le_add_left (div_le_div_of_nonneg_right
      sh hτ.le) τ)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at r
    nlinarith [mul_le_mul_of_nonneg_left r (by positivity : (0 : ℝ) ≤ 2 * A)]
  refine (Finset.sum_le_sum fun i _ => hDistAtIndex i).trans ?_
  have hB : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]; rw [div_le_iff₀ (by positivity)] at hIndexJ; nlinarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 * A),
    mul_le_mul_of_nonneg_left hATauLeEpsTwelfth hJ₀.le]
end AuxiliaryTheory.PrimeCoordinates
