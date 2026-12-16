/- Reading edition
Constructs a flat cone from window generators and derives explicit Gram formulas,
additivity, scaling and congruence invariance for their weighted sums.
-/

module

public import P.PrimeCoordinates.W.WindowIndicatorDigitSumGramPart2
public import P.PrimeCoordinates.C.ControlledSpanGramIdentity

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitCombination
open MetricCone
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPosition2 (T : ∀ l : Λ, IntervalDimensionModel D n η l) (E : SampleDomain → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jets (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPosition2 T E ((T l).G j E) (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E)
  | combined_hypotheses : GeneralPosition2 T E (complementWindowLevel D n η Λ E) (complementWindowLevel D n η Λ E)
  | top : GeneralPosition2 T E (partitionValue W E) (partitionValue W E)
def cone2 (T : ∀ l : Λ, IntervalDimensionModel D n η l) (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (GeneralPosition2 T E) x y}
structure SeparatedWindows (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, WindowParameterBounds p η l
  hDisjoint7 : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → upperWindow η l ≤ lo η l'

variable (T : ∀ l : Λ, IntervalDimensionModel D n η l) (E : SampleDomain → ZMod (p ^ n))
theorem generator_mem_cone2 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ cone2 T E := ⟨_, .gen (.jets l hj)⟩
theorem top_mem2 : partitionValue W E ∈ cone2 T E := ⟨_, .gen .top⟩
theorem span_weightedGeneratorSum (a : Λ × Fin n → ℝ≥0) : Span (GeneralPosition2 T E) (weightedGeneratorSum T a E)
    (coneSum Finset.univ fun q => a q • weighted_digit_sum_mem D n (prefixWindowWeight η q.1 (q.2 + 1)) E) :=
  Span.coneSum fun q _ => .smul _ (.gen (.jets q.1 q.2.isLt))
theorem weighted_sum_mem (a : Λ × Fin n → ℝ≥0) : weightedGeneratorSum T a E ∈ cone2 T E := ⟨_, span_weightedGeneratorSum T E a⟩
variable [W.IsDense] {E} (hE : Uniform2 E)
include hE
omit T in
theorem fixed_by_stabilizer_of_determined_by2 : Invariant2 E (complementWindowLevel D n η Λ E) :=
  (weighted_digit_sum_symmetric fun _ => complementWindow_admissible).eqv.perm_apply_eq_of_fixes_torsion hE
theorem GeneralPosition2.perm_apply_eq_of_fixes_torsion {T : ∀ l : Λ, IntervalDimensionModel D n η l} {x y : W.M.F} (h : GeneralPosition2 T E x y) : Invariant2 E x := by
  cases h
  exacts [((T _).up_symmetric _ ‹_›).eqv.perm_apply_eq_of_fixes_torsion hE, fixed_by_stabilizer_of_determined_by2 hE, partitionElement_fixedByStabilizer hE.1]
theorem gram_generator_nonneg (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : Invariant2 E u) :
    0 ≤ pairing2 ((T l).G j E) u :=
  gram_nonneg_of_le_self ((T l).up_symmetric j hj) ((T l).generator_mono j j le_rfl hj) hE (hu.fixed_by_finite_coord_stabilizer hE.1)
theorem gram_generators_lower_bound (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * dyadicScale η ≤ pairing2 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := gram_lower_of_approx_shift ((T l).up_symmetric j hn) (ϱ := 1) (by simpa using (T l).generator_le_smul_partition j hn) hE.1
    (f := id) hE (((T l).up_symmetric j' hj').eqv.perm_apply_eq_of_fixes_torsion hE)
    (approx_le_iff_shift_invariant.1 (app_le_app_iff.1 ((T l).generator_mono j j' hj hj')) E hE)
  simpa [((T l).gram_partition_generator j hn E hE).2] using this
variable {T} (h : SeparatedWindows p η Λ)
include h
private theorem gram_digit_le_generator (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPosition2 T E x y) :
    pairing2 (weighted_digit_sum_mem D n (prefixWindowWeight η l j) E) y ≤ pairing2 ((T l).G j E) x := by
  have fix := GeneralPosition2.perm_apply_eq_of_fixes_torsion hE hx
  have hl := h.par l l.2
  cases hx with
  | @jets l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with hjLe2 | hjLe2
      · exact (gram_lowWindow_nested hE hl hjLe2 hj').trans_le (gram_generators_lower_bound T hE l hjLe2 hj')
      · simpa only [inner_comm] using (gram_lowWindow_nested hE hl hjLe2 hj).trans_le (gram_generators_lower_bound T hE l hjLe2 hj)
    · exact (gram_eq2 hE h.hDisjoint7 l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (gram_generator_nonneg T hE l hj fix)
  | combined_hypotheses => exact (gram_lowWindow_complement hE l.2 hj).trans_le (gram_generator_nonneg T hE l hj fix)
  | top => rw [gram_lowWindow_top hE hl hj, inner_comm, ((T l).gram_partition_generator j hj E hE).1]
private theorem gram_rel_mono {x y x' y' : W.M.F} (hx : GeneralPosition2 T E x y) (hx' : GeneralPosition2 T E x' y') :
    pairing2 y y' ≤ pairing2 x x' := by
  cases hx with
  | jets l hj => exact gram_digit_le_generator hE h l hj hx'
  | combined_hypotheses => cases hx' with
    | jets l hj => simpa only [inner_comm] using gram_digit_le_generator hE h l hj .combined_hypotheses
    | _ => exact le_rfl
  | top => cases hx' with
    | jets l hj => simpa only [inner_comm] using gram_digit_le_generator hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem exists_controlled_span_data : ∃ targetElement, ControlledSpanData (prefixPartitionSum W n E) targetElement (digitSumSet D E) (GeneralPosition2 T E) ∧
    ∀ u : W.M.F, GloballyFixed u → Filtration2.CancelsOnSteps (prefixPartitionSum W n E) targetElement u ∧ pairing2 (prefixPartitionSum W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨of_equiv2, ⟨hUpper, hUpperSpec⟩, ⟨hOpen, hOpenSpec⟩, eval_pairing_cancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  refine ⟨_, ⟨of_equiv2, digitSumSet_flat hE, fun _ ⟨γ, hγ, e⟩ => e ▸ eval_pairing_cancels γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => gram_rel_mono hE h⟩,
    fun u hu => (cancellation_and_gram_of_invariant of_equiv2 ⟨hUpper, hUpperSpec.finitely_supported hE.1⟩ ⟨hOpen, hOpenSpec.finitely_supported⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => is_admissible_weight_prefix_window _ _ i, rfl⟩, ⟨_, fun _ => complementWindow_admissible, rfl⟩,
    ⟨_, fun _ => is_admissible_weight_one, (weighted_digit_sum_one hE).symm⟩, (T _).generator_controlled_by_digit_sum _ ‹_› E hE, .refl2 _ _, .refl2 _ _]
variable (T) in
theorem cone_flat : FlatSubcone (cone2 T E) :=
  let ⟨_, hG, _⟩ := exists_controlled_span_data T hE h
  hG.flatSubcone_domain
theorem mem_cone_polar_and_fixed {x : W.M.F} (hx : x ∈ cone2 T E) : InFixedPolar x ∧ Invariant2 E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := exists_controlled_span_data T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.combine_mem hy
  refine ⟨?_, hy.left_mem (stabilizer_fixed_closed_subcone E).1 fun _ _ => GeneralPosition2.perm_apply_eq_of_fixes_torsion hE⟩
  simpa using ControlledApprox.outputNode hG.of_equiv2 (hG.eval_pairing_cancels _ (hG.combine_mem hy)) (hG.controlledApprox hy)
    ((weighted_digit_sum_symmetric hγ).outputNode E hE) hk 0
variable (T)
theorem gram_generators_eq (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    pairing2 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * dyadicScale η else 0 := by
  obtain ⟨_, hG, -⟩ := exists_controlled_span_data T hE h
  have hl := h.par l l.2
  rw [hG.gram_eq (.gen (.jets l hj)) (.gen (.jets l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with hjLe2 | hjLe2
    · rw [gram_lowWindow_nested hE hl hjLe2 hj', min_eq_left hjLe2]
    · rw [inner_comm, gram_lowWindow_nested hE hl hjLe2 hj, min_eq_right hjLe2]
  · exact gram_eq2 hE h.hDisjoint7 l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem box_generators_complement_eq_top :
    coneSum Finset.univ (fun l => (T l).G n E) ⊞₂ complementWindowLevel D n η Λ E = partitionValue W E := by
  obtain ⟨_, hG, -⟩ := exists_controlled_span_data T hE h
  have s := (Span.coneSum (S := GeneralPosition2 T E) (s := .univ) fun l _ => .gen (.jets l le_rfl)).box (.gen .combined_hypotheses)
  rw [box_lowWindows_complement_eq_top hE h.hDisjoint7] at s
  exact hG.left_unique s (.gen .top)
theorem weightedGeneratorSum_controlled (a : Λ × Fin n → ℝ≥0) : ControlledApprox (prefixPartitionSum W n E) (weightedGeneratorSum T a E)
    (weighted_digit_sum_mem D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • windowIndicator η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := exists_controlled_span_data T hE h
  convert hG.controlledApprox (span_weightedGeneratorSum T E a) using 1
  rw [finsetBoxSum_congr fun q _ => (weighted_digit_sum_smul hE (is_admissible_weight_prefix_window q.1 (q.2 + 1)) (a q)).symm,
    box_sum_weighted_digit_sums (γ := fun q => a q • prefixWindowWeight η q.1 (q.2 + 1)) hE _
      fun q i => (is_admissible_weight_prefix_window _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, prefixWindowWeight, Nat.lt_add_one_iff, smul_ite]
private theorem smul_generator_mem_cone (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ cone2 T E :=
  ⟨_, .smul _ (.gen (.jets q.1 q.2.isLt))⟩
theorem weightedGeneratorSum_add (a b : Λ × Fin n → ℝ≥0) :
    weightedGeneratorSum T (a + b) E = weightedGeneratorSum T a E ⊞₂ weightedGeneratorSum T b E := by
  simp only [weightedGeneratorSum, Pi.add_apply, ← smul_box_smul_same]
  exact (cone_flat T hE h).finsetBoxSum_box (fun q _ => smul_generator_mem_cone T hE h a q) fun q _ => smul_generator_mem_cone T hE h b q
theorem weightedGeneratorSum_single {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    weightedGeneratorSum T a E = a q • (T q.1).G (q.2 + 1) E :=
  (cone_flat T hE h).finsetBoxSum_eq_single (Finset.mem_univ q) (smul_generator_mem_cone T hE h a q)
    fun q' _ e => by rw [ha q' e, MetricCone.zero_smul2]
theorem gram_digit_combination_eq_sum {z : W.M.F} (hz : z ∈ cone2 T E) (a : Λ × Fin n → ℝ≥0) :
    pairing2 z (weightedGeneratorSum T a E) = ∑ l, ∑ j, a (l, j) * pairing2 z ((T l).G (j + 1) E) := by
  simp only [weightedGeneratorSum, (cone_flat T hE h).sum_inner_le_inner_finset_box_sum hz fun q _ => smul_generator_mem_cone T hE h a q, inner_smul_right2]
  exact Fintype.sum_prod_type _
private theorem gram_weighted_sum_generator (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    pairing2 (weightedGeneratorSum T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * dyadicScale η) := by
  rw [inner_comm, gram_digit_combination_eq_sum T hE h (generator_mem_cone2 T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [gram_generators_eq T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [gram_generators_eq T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem gram_weightedGeneratorSums (a b : Λ × Fin n → ℝ≥0) : pairing2 (weightedGeneratorSum T a E) (weightedGeneratorSum T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η := by
  simp only [gram_digit_combination_eq_sum T hE h (weighted_sum_mem T E a), gram_weighted_sum_generator T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem gram_weightedGeneratorSum_top (a : Λ × Fin n → ℝ≥0) :
    pairing2 (weightedGeneratorSum T a E) (partitionValue W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * dyadicScale η := by
  simp [inner_comm _ (partitionValue W E), gram_digit_combination_eq_sum T hE h (top_mem2 T E), ((T _).gram_partition_generator _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem equivariant_polar_family_of_weights2 (a : Λ × Fin n → ℝ≥0) : EquivariantPolarFamily (weightedGeneratorSum T a) := by
  refine ⟨fun g E' hRenamed => ?_, fun E' hRenamed => (mem_cone_polar_and_fixed hRenamed h (weighted_sum_mem T E' a)).1⟩
  simp only [weightedGeneratorSum, smul_finset_box_sum, smul_comm g, ((T _).up_symmetric _ (Fin.isLt _)).eqv g E' hRenamed]
omit [W.IsDense] hE h
theorem digit_combination_zero (E : SampleDomain → ZMod (p ^ n)) : weightedGeneratorSum T 0 E = 0 :=
  finsetBoxSum_zero fun _ _ => MetricCone.zero_smul2 _
theorem weighted_sum_smul (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) :
    weightedGeneratorSum T (t • a) E = t • weightedGeneratorSum T a E :=
  (smul_box_sum _ _ _).trans (finsetBoxSum_congr fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem weightedGeneratorSum_unit_mul (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    weightedGeneratorSum T a (fun ω => β * E ω) = weightedGeneratorSum T a E :=
  finsetBoxSum_congr fun q _ => by rw [(T q.1).generator_unit_invariant _ q.2.isLt β E hE]
theorem weightedGeneratorSum_congr_mod (a : Λ × Fin n → ℝ≥0) {E E' : SampleDomain → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    weightedGeneratorSum T a E = weightedGeneratorSum T a E' :=
  finsetBoxSum_congr fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).G_eq_of_congr _ q.2.isLt E E' (e q.1 q.2 hq)]
end AuxiliaryTheory.PrimeCoordinates.DigitCombination
