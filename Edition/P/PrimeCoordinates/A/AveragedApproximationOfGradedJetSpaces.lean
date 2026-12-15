/- Reading edition
Controls rounding errors by disjoint exceptional sets and vanishing tails to approximate
graded jet space filtrations within an arbitrarily small average distance.
-/

module

public import P.PrimeCoordinates.A.AgreementThroughGradedJets
public import P.PrimeCoordinates.C.ClippedFloorAndGradedRepresentatives

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
open LocalModels
open Set

private def floorMismatchSet (J i : ℕ) : Set (ℝ × ℝ) := {q | ⌊q.1 + (i - ⌊J * (q.1 - q.2)⌋) / J⌋ ≠ ⌊q.2 + i / J⌋}

private theorem measurable_set_floor_mismatch (J i : ℕ) : MeasurableSet (floorMismatchSet J i) := by
  have m : Measurable fun q : ℝ × ℝ => (⌊J * (q.1 - q.2)⌋ : ℝ) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp (Int.measurable_floor.comp (by fun_prop))
  exact (measurableSet_eq_fun (Int.measurable_floor.comp (by fun_prop))
    (Int.measurable_floor.comp (by fun_prop))).compl

private theorem exists_integer_of_floor_mismatch {J i : ℕ} (hIndexJ : 0 < J) {q : ℝ × ℝ} (h : q ∈ floorMismatchSet J i) :
    ∃ k : ℤ, J * q.2 < (J * k - i : ℤ) ∧ ((J * k - i : ℤ) : ℝ) < J * q.2 + 1 := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hIndexJ
  have h₁ := Int.floor_le (J * (q.1 - q.2))
  have h₂ := Int.lt_floor_add_one (J * (q.1 - q.2))
  set m := ⌊J * (q.1 - q.2)⌋
  have hMulDivEq : J * (q.1 + (i - m) / J) = J * q.1 + (i - m) := by field_simp
  have ex : J * (q.2 + i / J) = J * q.2 + i := by field_simp
  have le : q.2 + i / J ≤ q.1 + (i - m) / J := le_of_mul_le_mul_left (by rw [ex, hMulDivEq]; linarith) hJ'
  have h₃ := mul_lt_mul_of_pos_left (Int.floor_lt.1 (lt_of_le_of_ne (Int.floor_mono le) (Ne.symm h))) hJ'
  have h₄ := mul_le_mul_of_nonneg_left (Int.floor_le (q.1 + (i - m) / J)) hJ'.le
  refine ⟨⌊q.1 + (i - m) / J⌋, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem pairwise_disjoint_floor_mismatch {J : ℕ} : Pairwise (Function.onFun Disjoint fun i : Fin J => floorMismatchSet J i) := by
  refine fun i i' ne => Set.disjoint_left.2 fun q h h' => ne (Fin.ext ?_)
  obtain ⟨k, h₁, h₂⟩ := exists_integer_of_floor_mismatch i.pos h
  obtain ⟨k', h₃, h₄⟩ := exists_integer_of_floor_mismatch i.pos h'
  have l₁ : (J * k - i : ℤ) < J * k' - i' + 1 := by exact_mod_cast h₂.trans (add_lt_add_left h₃ 1)
  have l₂ : (J * k' - i' : ℤ) < J * k - i + 1 := by exact_mod_cast h₄.trans (add_lt_add_left h₁ 1)
  have b₁ : ((i : ℕ) : ℤ) < J := by exact_mod_cast i.2
  have b₂ : ((i' : ℕ) : ℤ) < J := by exact_mod_cast i'.2
  have e : k = k' := by
    rcases lt_trichotomy k k' with l | l | l
    · nlinarith [Int.natCast_nonneg i', mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
    · exact l
    · nlinarith [Int.natCast_nonneg i, mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt l) (Int.natCast_nonneg J)]
  subst e
  omega

private theorem clamped_floor_eq_of_no_mismatch {Q ϱ a b : ℝ} {J R R' : ℕ} (hQ : 1 ≤ Q) (hR : (R : ℝ) = ϱ * Q) (hR' : (R' : ℝ) = 2 * J * R)
    (i : Fin J) (ha : |a| ≤ ϱ - 1) (hb : |b| ≤ ϱ - 1) (h : (Q * a, Q * -b) ∉ floorMismatchSet J i) {m : ℤ}
    (hm : m = clippedFloor2 R' (Q * J * (a + b) + 0)) :
    clippedFloor2 R (Q * a + Int.fract ((((i : ℕ) : ℝ) - m) / J)) + ⌊(((i : ℕ) : ℝ) - m) / J⌋ =
      clippedFloor2 R (Q * -b + (i : ℕ) / J) := by
  have hIndexJ : (0 : ℝ) < J := Nat.cast_pos.2 i.pos
  have bound : ∀ {x θ : ℝ}, |x| ≤ ϱ - 1 → 0 ≤ θ → θ ≤ 1 → |Q * x + θ| ≤ R := fun {x θ} hx h₀ h₁ => by
    rw [abs_le] at hx ⊢
    constructor <;> nlinarith [hx.1, hx.2]
  have e : Q * J * (a + b) + 0 = J * (Q * a - Q * -b) := by ring
  have hV : |J * (Q * a - Q * -b)| ≤ R' := by
    have h₁ := bound ha le_rfl zero_le_one
    have h₂ := bound (x := -b) (by rwa [abs_neg]) le_rfl zero_le_one
    rw [add_zero] at h₁ h₂
    rw [abs_mul, abs_of_pos hIndexJ, hR']
    nlinarith [abs_sub (Q * a) (Q * -b)]
  rw [e, clipped_floor_eq_floor hV] at hm
  rw [clipped_floor_eq_floor (bound ha (Int.fract_nonneg _) (Int.fract_lt_one _).le),
    clipped_floor_eq_floor (bound (by rwa [abs_neg]) (by positivity) ((div_le_one hIndexJ).2 (Nat.cast_le.2 i.2.le))),
    ← Int.floor_add_intCast, add_assoc, Int.fract_add_floor, hm]
  exact not_not.1 h

variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] {Λ : FrobeniusData K} {α α' β β' : M.F}

omit [Infinite K] in
theorem CompatibleOppositePairs2.box_opposite_pairs_compatible (H : CompatibleOppositePairs2 α α' β β') : Filtration2.IsOpposite (α ⊞₂ β) (α' ⊞₂ β') ∧ Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') α ∧
    Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') α' := by
  have k := H.opposite2.compatible_pairs_swap H.second_opposite H.eval_pairing_cancels.1 H.eval_pairing_cancels.2
  have k₁ := (H.opposite2.compatible_iff_inner_add_eq_zero _).1 k.1
  have k₂ := (H.opposite2.compatible_iff_inner_add_eq_zero _).1 k.2
  obtain ⟨o, par⟩ := MetricCone.box_opposite_pairs_compatible H.opposite2 H.second_opposite k₁ k₂
  exact ⟨o, (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 (par _ k₁ ((H.second_opposite.compatible_iff_inner_add_eq_zero _).1 H.second_opposite.compatible_left)),
    (Filtration2.IsOpposite.compatible_iff_inner_add_eq_zero o _).2 (par _ k₂ ((H.second_opposite.compatible_iff_inner_add_eq_zero _).1 H.second_opposite.compatible_right))⟩

omit [Infinite K] in
theorem CompatibleOppositePairs2.cancels_on_steps_of_discretization (H : CompatibleOppositePairs2 α α' β β') {κ θ R e} (he : IsRoundedCell (α ⊞₂ β) (α' ⊞₂ β') κ θ R e) (j τ ϱ) :
    Filtration2.CancelsOnSteps e.z e.z' (primePowerCell p H.second_opposite j τ ϱ).z ∧ Filtration2.CancelsOnSteps e.z e.z' (primePowerCell p H.second_opposite j τ ϱ).z' :=
  (primePowerCell_spec p H.second_opposite j τ ϱ).cancels_cell_of_cancels e.of_equiv2 (he.eval_pairing_cancels H.box_opposite_pairs_compatible.2.1) (he.eval_pairing_cancels H.box_opposite_pairs_compatible.2.2)

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : Filtration2.Flat (M.Sub Unit) ν} {a b : Ω → ℝ}

private def largeValueSet (a b : Ω → ℝ) (ϱ : ℕ) : Set Ω := {ω | (ϱ : ℝ) - 1 < |a ω|} ∪ {ω | (ϱ : ℝ) - 1 < |b ω|}

private theorem measurable_set_tail_union (ha : Measurable a) (hb : Measurable b) (ϱ : ℕ) : MeasurableSet (largeValueSet a b ϱ) :=
  (measurableSet_lt measurable_const (by fun_prop)).union (measurableSet_lt measurable_const (by fun_prop))

private theorem measure_tail_union_tendsto_zero (ha : Measurable a) (hb : Measurable b) :
    Tendsto (fun ϱ => ν.real (largeValueSet a b ϱ)) atTop (𝓝 0) := by
  have anti : Antitone (largeValueSet a b) := fun m n h =>
    have le : (m : ℝ) - 1 ≤ n - 1 := sub_le_sub_right (Nat.cast_le.2 h) 1
    union_subset_union (fun _ hω => le.trans_lt hω) fun _ hω => le.trans_lt hω
  have lim := tendsto_measure_iInter_atTop (μ := ν) (fun ϱ => (measurable_set_tail_union ha hb ϱ).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have empty : ⋂ ϱ, largeValueSet a b ϱ = ∅ := eq_empty_of_forall_notMem fun ω hω => by
    obtain ⟨n, hn⟩ := exists_nat_ge (|a ω| + |b ω| + 1)
    rcases mem_iInter.1 hω n with h | h <;> linarith [mem_ofPred_eq ▸ h, abs_nonneg (a ω), abs_nonneg (b ω)]
  rw [empty, measure_empty] at lim
  exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim

private theorem jet_step_dist_le_exception_measure (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β) (ha : Φ.Rep a α)
    (ha' : Φ.Rep (fun ω => -a ω) α') (hb : Φ.Rep b β) (hb' : Φ.Rep (fun ω => -b ω) β') (ξ : ProjectiveFiltration Λ M)
    (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K) {J : ℕ} (ϱ j : ℕ) (i : Fin J)
    {e c : LocalModels.CellDecomposition M} (he : IsRoundedCell (α ⊞₂ β) (α' ⊞₂ β') ((p : ℝ≥0) ^ j * J) 0 (2 * J * (ϱ * p ^ j)) e)
    (hc : GluedAlongPieces e c fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (t : ℝ) :
    ValuedLattice.dist2 ((ξ.gradedJetSpace j s c).step t) ((ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)).step t) ≤
      4 * ν.real (largeValueSet a b ϱ ∪ (fun ω => ((p : ℝ) ^ j * a ω, (p : ℝ) ^ j * -b ω)) ⁻¹' floorMismatchSet J i) := by
  have haMap := Φ.measurable_coe_real ha
  have hMeasB := Φ.measurable_coe_real hb
  let k : ℤ → ℤ := fun m => if m ∈ pieceRange e then ⌊(((i : ℕ) : ℝ) - m) / J⌋ else 0
  obtain ⟨c', hc'⟩ := exists_glued_cell (R := ϱ * p ^ j + (pieceRange e).sup fun m => (k m).natAbs) e
    (fun m => shiftCell (primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (k m))
    (fun m => add_le_add (primePowerCell_spec p H.second_opposite j _ ϱ).range.le (by
      by_cases hm : m ∈ pieceRange e
      · exact Finset.le_sup (f := fun m => (k m).natAbs) hm
      · simp [k, hm]))
    fun m => shiftCell_cancels (H.cancels_on_steps_of_discretization he j _ ϱ) _
  rw [← gradedJet_eq_of_shift j s hc hc' ξ (fun t => he.eval_pairing_cancels (hξ t)) fun m => H.cancels_on_steps_of_discretization he j _ ϱ]
  have grading_rep := he.grading_rep (Φ.add ha hb) (by simpa only [neg_add] using Φ.add ha' hb')
  have mem : ∀ x, clippedFloor2 (2 * J * (ϱ * p ^ j)) x ∈ pieceRange e := fun x => by
    rw [pieceRange, he.range]
    exact clipped_floor_mem_Icc _ x
  refine (hc'.grading_rep grading_rep (fun ω => mem _) fun m => ((primePowerCell_spec p H.second_opposite j _ ϱ).grading_rep ha ha').shift (k m)).dist_jet_step_le_of_agree_off
    ((primePowerCell_spec p hβ j _ ϱ).grading_rep hb' (by simpa only [neg_neg] using hb))
    ((measurable_set_tail_union haMap hMeasB ϱ).union ((measurable_set_floor_mismatch J i).preimage (by fun_prop))) (fun ω hω => ?_) ξ j s t
  simp only [largeValueSet, mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage] at hω
  simp only [k, mem, ite_true]
  push_cast
  exact clamped_floor_eq_of_no_mismatch (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos)) (by push_cast; rfl) (by push_cast; rfl) i
    hω.1.1 hω.1.2 hω.2 rfl
end Flat

private theorem sqrt_four_mul_le_div_add {x τ : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) : √(4 * x) ≤ x / τ + τ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have : x = x / τ * τ := by field_simp
  nlinarith [sq_nonneg (x / τ - τ)]

theorem exists_average_jet_dist_le (hM : M.mass2 = 1) (H : CompatibleOppositePairs2 α α' β β') (hβ : Filtration2.IsOpposite β' β) (ξ : ProjectiveFiltration Λ M)
    (hξ : ∀ t, Filtration2.CancelsOnSteps (α ⊞₂ β) (α' ⊞₂ β') (ξ.eval2 t)) (s : OnePoint K) {ε : ℝ} (hε : 0 < ε) :
    ∃ rhoThreshold J : ℕ, 0 < J ∧ ∀ ϱ ≥ rhoThreshold, ∀ j, ∃ (e : LocalModels.CellDecomposition M) (c : Fin J → LocalModels.CellDecomposition M) (κ : ℝ≥0) (R : ℕ), κ ≠ 0 ∧
      IsRoundedCell (α ⊞₂ β) (α' ⊞₂ β') κ 0 R e ∧
      (∀ i, GluedAlongPieces e (c i) fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) ∧
      ∑ i, dist (ξ.gradedJetSpace j s (c i)) (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) ≤ J * ε := by
  have swap := H.opposite2.compatible_pairs_swap H.second_opposite H.eval_pairing_cancels.1 H.eval_pairing_cancels.2
  have comm : Filtration2.CompatibleOppositePairs (fun i : Bool => cond i α β) fun i => cond i α' β' :=
    ⟨fun i => by cases i; exacts [H.opposite2, H.second_opposite], fun i j => by
      cases i <;> cases j
      exacts [⟨H.opposite2.compatible_left, H.opposite2.compatible_right⟩, swap, H.eval_pairing_cancels, ⟨H.second_opposite.compatible_left, H.second_opposite.compatible_right⟩]⟩
  obtain ⟨Ω, _, ν, _, Φ, f, rep⟩ := comm.exists_flat_rep_neg
  obtain ⟨ha, ha'⟩ : Φ.Rep (f true) α ∧ Φ.Rep (fun ω => -f true ω) α' := rep true
  obtain ⟨hb, hb'⟩ : Φ.Rep (f false) β ∧ Φ.Rep (fun ω => -f false ω) β' := rep false
  obtain ⟨A, hA⟩ := ((Filtration2.tendsto_dist_truncate ξ).eventually_le_const (show 0 < ε / 4 by positivity)).exists
  obtain ⟨τ, hτ, hATauLe⟩ : ∃ τ : ℝ, 0 < τ ∧ A * τ ≤ ε / 12 := by
    refine ⟨ε / 12 / (A + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨J, hIndexJ⟩ := exists_nat_ge (1 / τ ^ 2)
  have hJ₀ : (0 : ℝ) < J := lt_of_lt_of_le (by positivity) hIndexJ
  obtain ⟨rhoThreshold, hEventually⟩ := eventually_atTop.1
    ((measure_tail_union_tendsto_zero (ν := ν) (Φ.measurable_coe_real ha) (Φ.measurable_coe_real hb)).eventually_le_const (show 0 < τ ^ 2 by positivity))
  refine ⟨rhoThreshold, J, Nat.cast_pos.1 hJ₀, fun ϱ hRhoGe j => ?_⟩
  have hκ : (p : ℝ≥0) ^ j * J ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) (by exact_mod_cast hJ₀.ne')
  obtain ⟨e, he⟩ := exists_roundedCell H.box_opposite_pairs_compatible.1 hκ 0 (2 * J * (ϱ * p ^ j))
  choose c hc using fun i : Fin J => exists_glued_cell e
    (fun m => primePowerCell p H.second_opposite j (Int.fract ((((i : ℕ) : ℝ) - m) / J)) ϱ) (fun m => (primePowerCell_spec p H.second_opposite j _ ϱ).range.le)
    fun m => H.cancels_on_steps_of_discretization he j _ ϱ
  refine ⟨e, c, _, _, hκ, he, hc, ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin J → Set Ω, ∀ i,
    B i = (fun ω => ((p : ℝ) ^ j * f true ω, (p : ℝ) ^ j * -f false ω)) ⁻¹' floorMismatchSet J i := ⟨_, fun _ => rfl⟩
  have sum : ∑ i, ν.real (B i) ≤ 1 := by
    have haMap := Φ.measurable_coe_real ha
    have hMeasB := Φ.measurable_coe_real hb
    have := sum_measureReal_le_measureReal_univ (μ := ν) (s := Finset.univ) (t := B)
      (fun i _ => hB i ▸ (measurable_set_floor_mismatch J i).preimage (by fun_prop))
      fun i _ i' _ ne => by simpa only [Function.onFun, hB] using (pairwise_disjoint_floor_mismatch ne).preimage _
    rwa [Φ.real_univ_eq_rank, show mass2 (M.Sub Unit) = 1 from hM] at this
  have term : ∀ i, dist (ξ.gradedJetSpace j s (c i)) (ξ.gradedJetSpace j s (primePowerCell p hβ j ((i : ℕ) / J) ϱ)) ≤
      ε / 2 + 2 * A * (2 * τ + ν.real (B i) / τ) := fun i => by
    have h₁ := Filtration2.dist_le_truncation_errors (jet_step_dist_le_exception_measure H hβ ha ha' hb hb' ξ hξ s ϱ j i he (hc i)) A
    rw [Filtration2.dist_truncate_eq_of_measure_eq (ξ.distribution_gradedJetSpace j s _), Filtration2.dist_truncate_eq_of_measure_eq (ξ.distribution_gradedJetSpace j s _), ← hB] at h₁
    have h₂ : ν.real (largeValueSet (f true) (f false) ϱ ∪ B i) / τ ≤ (τ ^ 2 + ν.real (B i)) / τ := by
      gcongr
      exact (measureReal_union_le _ _).trans (add_le_add_left (hEventually ϱ hRhoGe) _)
    rw [add_div, sq, mul_div_cancel_right₀ _ hτ.ne'] at h₂
    have h₃ := sqrt_four_mul_le_div_add (measureReal_nonneg (μ := ν) (s := largeValueSet (f true) (f false) ϱ ∪ B i)) hτ
    have h₄ := mul_le_mul_of_nonneg_left (h₃.trans (add_le_add_left h₂ τ)) (show (0 : ℝ) ≤ 2 * A by positivity)
    rw [NNReal.coe_natCast] at h₁
    linarith
  refine (Finset.sum_le_sum fun i _ => term i).trans ?_
  have h₅ : (∑ i, ν.real (B i)) / τ ≤ J * τ := by
    rw [div_le_iff₀ hτ]
    rw [div_le_iff₀ (by positivity)] at hIndexJ
    linarith
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left h₅ (show (0 : ℝ) ≤ 2 * A by positivity), mul_le_mul_of_nonneg_left hATauLe hJ₀.le]

end AuxiliaryTheory.PrimeCoordinates
