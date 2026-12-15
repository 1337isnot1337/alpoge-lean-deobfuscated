/- Reading edition
Defines generator sets from window-weighted digit schemes and proves their cone is a flat
subcone of fixed polar elements, with Gram pairings, additivity, scaling and complement
identities.
-/

module
public import P.CoordinateModels.Z.ZetaEmbeddingsOfLevelLatticesPart3
public import P.CoordinateModels.W.WeightedLevelFunctionSchemesPart2
public import P.PrimeCoordinates.D.DigitCombinationGramIdentitiesPart2
import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
import P.PrimeCoordinates.M.ModularReductionLevelLiftPart2
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamiliesPart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}

def combined_hypotheses (D : WeightedSupportSystem W) (n : ℕ) : LevelFunction W n := weighted_digit_sum_mem D n fun _ => 1 - windowOne p

open AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry in
private theorem gram_partition_eq_of_fixed_reduction [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E)
    {x : W.M.F} (hx : Invariant2 (reduce2 p j ∘ E) x) : pairing2 (partitionValue W E) x = pairing2 (partitionValue W (reduce2 p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := nondegenerate_complementary_digits hE hs
  have hi : Indep (digitsEquiv p (Finset.range n \ Finset.range j) E) (digitsEquiv p (Finset.range j) E) :=
    indep_digits_of_disjoint hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : partitionValue W E =
      partitionValue W (digitsEquiv p (Finset.range n \ Finset.range j) E) ⊞₂ partitionValue W (digitsEquiv p (Finset.range j) E) := by
    rw [box_comm, ← (partitionElement_pair_of_indep hi.symm).1, partition_eq_all_digits (j := n)]
    refine partitionElement_eq_of_refines ((digits_determinedBy_iff).2 fun ω ω' e i hi' => ?_) (determinedBy_digits_of_eq fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : Invariant2 (digitsEquiv p (Finset.range j) E) x :=
    hx.mono (determinedBy_digits_of_eq fun ω ω' e => (reduce_eq_iff_low_digits_eq hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, partition_reduce_eq_low_digits hj]
  exact gram_box_of_indep hi (polar_partitionElement hu.snd.1) (partitionElement_fixedByStabilizer hu.snd.1) (partitionElement_fixedByStabilizer hu.toPaired.1) hx'

namespace Scheme2
variable (S : Scheme2 D)

def coneGenerators (n : ℕ) (E : SampleDomain → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, isWindowWeight p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = combined_hypotheses D n E ∨ x = partitionValue W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : LevelFunction W n := fun E =>
  S.Z (lam • windowOne p - γ) n E ⊞₂ lam • combined_hypotheses D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : SampleDomain → ZMod (p ^ n)} {lam : ℝ≥0}

theorem generator_full_eq_scheme (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => reduce_self _)

theorem generator_up (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  RowInterpolation.up_up h h' _

theorem generator_zero_level (hγ : isWindowWeight p γ) (hE : Uniform2 E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (RowInterpolation.nondegenerate_reduce (Nat.zero_le n) hE)

theorem up_symmetric (hγ : isWindowWeight p γ) (hj : j ≤ n) : EquivariantPolarFamily (S.G γ n j) :=
  RowInterpolation.symmetric_up2 hj (S.symmetric2 γ j hγ)

theorem generator_fixed_by_reduced_stabilizer (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) : Invariant2 (reduce2 p j ∘ E) (S.G γ n j E) :=
  (S.symmetric2 γ j hγ).eqv.perm_apply_eq_of_fixes_torsion (RowInterpolation.nondegenerate_reduce hj hE)

theorem generator_unit_invariant (hγ : isWindowWeight p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  RowInterpolation.up_unit_invariant hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem generator_controlled_by_digit_sum (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    ControlledApprox (prefixPartitionSum W n E) (S.G γ n j E) (weighted_digit_sum_mem D n (fun i => if i < j then γ else 0) E) := by
  have hr := RowInterpolation.nondegenerate_reduce hj hE
  have h := approx_pull hj hE (S.generator_fixed_by_reduced_stabilizer hγ hj hE) ((weighted_digit_sum_symmetric (D := D) fun _ => hγ.1).eqv.perm_apply_eq_of_fixes_torsion hr)
    (S.controlled_approx_of_same_point γ j _ hγ hr)
  convert h using 1
  exact (weighted_digit_sum_up hj (fun _ => hγ.1) hE).symm

theorem gram_partition_generator (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (partitionValue W E) (S.G γ n j E) = j * logIntegral p γ := by
  rw [gram_partition_eq_of_fixed_reduction hj hE (S.generator_fixed_by_reduced_stabilizer hγ hj hE)]
  exact S.mass γ j _ hγ (RowInterpolation.nondegenerate_reduce hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem isAdmissibleWeight_low (hγ : isWindowWeight p γ) (j i : ℕ) : isAdmissibleWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, DigitCombination.zero_weight_admissible]

omit [W.IsDense] in
private theorem complement_weight_admissible : isAdmissibleWeight p (1 - windowOne p) := DigitCombination.is_admissible_weight_one.sub2 isWindowWeight_windowOne.1.1

omit [W.IsDense] in
private theorem weight_mul_complement_eq_zero (hγ : isWindowWeight p γ) (μ : ℝ) : (γ μ * (1 - windowOne p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ admissibleWindow p
  · simp [windowOne, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem indicator_add_complement : windowOne p + (1 - windowOne p) = 1 := by
  ext μ
  by_cases h : μ ∈ admissibleWindow p <;> simp [windowOne, h]

omit [W.IsDense] in
private theorem weight_le_smul_indicator (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • windowOne p := fun μ => by
  by_cases h : μ ∈ admissibleWindow p
  · simpa [windowOne, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem supported_smul_indicator_sub (hγ : isWindowWeight p γ) (lam : ℝ≥0) : isWindowWeight p (lam • windowOne p - γ) :=
  (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1

theorem complement_digit_sum_symmetric2 (n : ℕ) : EquivariantPolarFamily (combined_hypotheses D n) := weighted_digit_sum_symmetric fun _ => complement_weight_admissible

include S in
private theorem gram_weightedDigitSum_low_eq_sum (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, isAdmissibleWeight p (δ i)) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (weighted_digit_sum_mem D n δ E) = ∑ i ∈ Finset.range j, logInner p γ (δ i) := by
  rw [(weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) hδ 1 hE).2.2, D.measure_eq_canonical (by have := S.hScaledBound8; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂logMeasure p = if i < j then logInner p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, logInner]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem gram_weightedDigitSum_low_eq (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (weighted_digit_sum_mem D n (low γ' j') E) = (min j j' : ℕ) * logInner p γ γ' := by
  rw [S.gram_weightedDigitSum_low_eq_sum hγ hj hE (isAdmissibleWeight_low hγ' j')]
  have e : ∀ i, logInner p γ (low γ' j' i) = if i < j' then logInner p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, logInner]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem gram_weightedDigitSum_combined_eq_zero (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (combined_hypotheses D n E) = 0 := by
  rw [combined_hypotheses, S.gram_weightedDigitSum_low_eq_sum hγ hj hE fun _ => complement_weight_admissible]
  simp only [logInner, weight_mul_complement_eq_zero hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem gram_weightedDigitSum_partition (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (weighted_digit_sum_mem D n (low γ j) E) (partitionValue W E) = j * logIntegral p γ := by
  rw [← weighted_digit_sum_one hE, S.gram_weightedDigitSum_low_eq_sum hγ hj hE fun _ => DigitCombination.is_admissible_weight_one]
  simp [logInner, logIntegral]

private inductive LowRelation (S : Scheme2 D) (n : ℕ) (E : SampleDomain → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | jets {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : isWindowWeight p γ) (hj : j ≤ n) :
      LowRelation S n E (S.G γ n j E) (weighted_digit_sum_mem D n (low γ j) E)
  | combined_hypotheses : LowRelation S n E (combined_hypotheses D n E) (combined_hypotheses D n E)
  | top : LowRelation S n E (partitionValue W E) (partitionValue W E)

omit [W.IsDense] in
private theorem cone_iff_exists_related_span {x : W.M.F} : Cone (S.coneGenerators n E) x ↔ ∃ y, Span (LowRelation S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.jets hγ hj)⟩, ⟨_, .gen .combined_hypotheses⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | jets hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | combined_hypotheses => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem generator_mono_level (hγ : isWindowWeight p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  DigitCombination.taggedSlot_one_iff_le.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem LowRelation.fixedByStabilizer_left {S : Scheme2 D} (hE : Uniform2 E) {x y : W.M.F} (h : LowRelation S n E x y) : Invariant2 E x := by
  cases h with
  | jets hγ hj => exact (S.generator_fixed_by_reduced_stabilizer hγ hj hE).mono (DigitPartitionGeometry.determined_comp _ _)
  | combined_hypotheses => exact (complement_digit_sum_symmetric2 n).eqv.perm_apply_eq_of_fixes_torsion hE
  | top => exact partitionElement_fixedByStabilizer hE.1

private theorem gram_le_of_lowRelation (hγ : isWindowWeight p γ) (hj : j ≤ n) (hE : Uniform2 E) {x y : W.M.F}
    (hx : LowRelation S n E x y) : pairing2 (weighted_digit_sum_mem D n (low γ j) E) y ≤ pairing2 (S.G γ n j E) x := by
  cases hx with
  | jets hγ' hj' =>
    rw [S.gram_weightedDigitSum_low_eq hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | combined_hypotheses =>
    rw [S.gram_weightedDigitSum_combined_eq_zero hγ hj hE]
    exact gram_nonneg_of_le_self (S.up_symmetric hγ hj) (S.generator_mono_level hγ le_rfl hj) hE
      (((complement_digit_sum_symmetric2 n).eqv.perm_apply_eq_of_fixes_torsion hE).fixed_by_finite_coord_stabilizer hE.1)
  | top => rw [S.gram_weightedDigitSum_partition hγ hj hE, inner_comm, S.gram_partition_generator hγ hj hE]

private theorem gram_le_of_relations (hE : Uniform2 E) {x y x' y' : W.M.F} (hx : LowRelation S n E x y)
    (hx' : LowRelation S n E x' y') : pairing2 y y' ≤ pairing2 x x' := by
  cases hx with
  | jets hγ hj => exact S.gram_le_of_lowRelation hγ hj hE hx'
  | _ =>
    cases hx' with
    | jets hγ hj =>
      rw [inner_comm, inner_comm _ (S.G _ _ _ _)]
      exact S.gram_le_of_lowRelation hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem exists_stepLevel_relation (hE : Uniform2 E) :
    ∃ targetElement, ControlledSpanData (prefixPartitionSum W n E) targetElement (DigitCombination.digitSumSet D E) (LowRelation S n E) := by
  obtain ⟨B, hB⟩ := hE.exists_signed_digit_expansion2
  obtain ⟨hDigitSumsOpposite, -, -, hEvalPairingCancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  refine ⟨_, hDigitSumsOpposite, DigitCombination.digitSumSet_flat hE, ?_, ?_, ?_, fun x y x' y' => S.gram_le_of_relations hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact hEvalPairingCancels δ hδ
  · intro x y h
    cases h with
    | jets hγ hj => exact ⟨_, isAdmissibleWeight_low hγ _, rfl⟩
    | combined_hypotheses => exact ⟨_, fun _ => complement_weight_admissible, rfl⟩
    | top => exact ⟨_, fun _ => DigitCombination.is_admissible_weight_one, (weighted_digit_sum_one hE).symm⟩
  · intro x y h
    cases h with
    | jets hγ hj => exact S.generator_controlled_by_digit_sum hγ hj hE
    | _ => exact controlled_approx_of_eq (t := 0) rfl

theorem generator_cone_flat_polar_fixed (hE : Uniform2 E) : FlatSubcone {x | Cone (S.coneGenerators n E) x} ∧
    ∀ x, Cone (S.coneGenerators n E) x → InFixedPolar x ∧ Invariant2 E x := by
  obtain ⟨targetElement, G⟩ := S.exists_stepLevel_relation hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.flatSubcone_domain using 1
    exact Set.ext fun _ => S.cone_iff_exists_related_span
  obtain ⟨y, h⟩ := S.cone_iff_exists_related_span.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.combine_mem h
  refine ⟨by simpa using (ControlledApprox.slotCompression hE (by have := S.hScaledBound8; omega) hδ (G.controlledApprox h)).1 0, ?_⟩
  exact h.left_mem (stabilizer_fixed_closed_subcone E).1 fun _ _ => LowRelation.fixedByStabilizer_left hE

theorem generator_add_weight (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hj : j ≤ n) (hE : Uniform2 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨targetElement, G⟩ := S.exists_stepLevel_relation hE
  refine G.left_unique (.gen (.jets (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) (isAdmissibleWeight_low hγ' j) 1 hE).1]
  exact .box (.gen (.jets hγ hj)) (.gen (.jets hγ' hj))

theorem generator_smul_weight (hγ : isWindowWeight p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : Uniform2 E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨targetElement, G⟩ := S.exists_stepLevel_relation hE
  refine G.left_unique (.gen (.jets (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) (isAdmissibleWeight_low hγ j) c hE).2.1]
  exact .smul c (.gen (.jets hγ hj))

omit [W.IsDense] in
private theorem generator_mem_cone (hγ : isWindowWeight p γ) (hj : j ≤ n) : Cone (S.coneGenerators n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem generator_finset_sum {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, isWindowWeight p (f i))
    (hj : j ≤ n) (hE : Uniform2 E) : S.G (∑ i ∈ s, f i) n j E = coneSum s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [coneSum] using S.generator_smul_weight isWindowWeight.topPath 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.generator_add_weight (hf a (Finset.mem_insert_self a s)) (isWindowWeight.sum2 h) hj hE, ih h,
      finset_box_sum_insert_of_flat (S.generator_cone_flat_polar_fixed hE).1 ha fun i hi => S.generator_mem_cone (hf i hi) hj]

theorem generator_box_complement_eq_partition (hE : Uniform2 E) : S.G (windowOne p) n n E ⊞₂ combined_hypotheses D n E = partitionValue W E := by
  obtain ⟨targetElement, G⟩ := S.exists_stepLevel_relation hE
  refine G.left_unique (.box (.gen (.jets isWindowWeight_windowOne le_rfl)) (.gen .combined_hypotheses)) ?_
  rw [combined_hypotheses, ← (weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low isWindowWeight_windowOne n) (fun _ => complement_weight_admissible) 1 hE).1,
    DigitCombination.weighted_digit_sum_congr (γ' := fun _ => 1) (fun i hi => by simp [low, hi, indicator_add_complement]) E,
    weighted_digit_sum_one hE]
  exact .gen .top

theorem generator_mono (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : isWindowWeight p (γ' - γ) := hγ'.sub2 hγ.1.1
  refine DigitPartitionGeometry.le_congr_nondegenerate (DigitPartitionGeometry.le_box_right (S.up_symmetric hγ (hj.trans hj'))
    (S.up_symmetric hγ hj').eqv (S.up_symmetric hd hj').eqv (S.generator_mono_level hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.generator_add_weight hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem scaled_generator_box_complement (lam : ℝ≥0) (hE : Uniform2 E) :
    S.G (lam • windowOne p) n n E ⊞₂ lam • combined_hypotheses D n E = lam • partitionValue W E := by
  rw [S.generator_smul_weight isWindowWeight_windowOne lam le_rfl hE, ← MetricCone.smul_box, S.generator_box_complement_eq_partition hE]

theorem generator_le_smul_partition (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • partitionValue W E :=
  DigitPartitionGeometry.le_congr_nondegenerate (DigitPartitionGeometry.le_box_right (S.up_symmetric hγ hj)
    (S.up_symmetric (isWindowWeight_windowOne.smul lam) le_rfl).eqv ((complement_digit_sum_symmetric2 n).eqv.smul lam)
    (S.generator_mono hγ (isWindowWeight_windowOne.smul lam) (Scheme2.weight_le_smul_indicator hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.scaled_generator_box_complement lam hE

private theorem cone_co (hγ : isWindowWeight p γ) (lam : ℝ≥0) : Cone (S.coneGenerators n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.generator_full_eq_scheme]
  exact S.generator_mem_cone (supported_smul_indicator_sub hγ lam) le_rfl

theorem co_symmetric (hγ : isWindowWeight p γ) (lam : ℝ≥0) (n : ℕ) : EquivariantPolarFamily (S.co γ lam n) :=
  ⟨(S.symmetric2 _ n (supported_smul_indicator_sub hγ lam)).eqv.box ((complement_digit_sum_symmetric2 n).eqv.smul lam), fun _ hE =>
    ((S.generator_cone_flat_polar_fixed hE).2 _ (S.cone_co hγ lam)).1⟩

theorem generator_box_co_eq_smul_partition (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hE : Uniform2 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • partitionValue W E := by
  have hK := (S.generator_cone_flat_polar_fixed hE).1
  have hd := supported_smul_indicator_sub hγ lam
  simp only [co]
  rw [← S.generator_full_eq_scheme, ← hK.box_assoc2 (S.generator_mem_cone hγ le_rfl) (S.generator_mem_cone hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.generator_add_weight hγ hd le_rfl hE,
    add_tsub_cancel_of_le (Scheme2.weight_le_smul_indicator hγ le), S.scaled_generator_box_complement lam hE]

theorem gram_generator_co (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : Uniform2 E) :
    pairing2 (S.G γ n j E) (S.co γ lam n E) = j * (lam * logIntegral p γ - logInner p γ γ) := by
  have h := (S.generator_cone_flat_polar_fixed hE).1.add _ (S.generator_mem_cone hγ le_rfl) _ (S.cone_co hγ lam) _ (S.generator_mem_cone hγ hj)
  rw [S.generator_box_co_eq_smul_partition hγ le hE, inner_smul_right2, inner_comm, S.gram_partition_generator hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem exists_common_flat_orthogonal_cone {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, FlatSubcone ℒ ∧ (∀ α x, Cone (S.coneGenerators n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.coneGenerators n (E α)) x → Cone (S.coneGenerators n (E α')) x' →
        pairing2 x x' = 0 := by
  obtain ⟨hu, hi⟩ := nondegenerate_family_iff.1 hE
  obtain ⟨ℒ, hFamilySpec, sub, hN, -⟩ :=
    exists_common_flat_subcone hi (fun α => (S.generator_cone_flat_polar_fixed (hu α)).1) fun α x hx => (S.generator_cone_flat_polar_fixed (hu α)).2 x hx
  refine ⟨ℒ, hFamilySpec, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : Uniform2 (pair2 (E α) (E α')) := hE.comp (uniform_fibers_surjective_add_hom
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.generator_cone_flat_polar_fixed (hu α)).2 x hx
  have h := DigitPartitionGeometry.gram_box_of_indep h2.linear_independent_of_cover h1.1 h1.2 (stabilizer_fixed_closed_subcone _).1.zero
    ((S.generator_cone_flat_polar_fixed (hu α')).2 x' hx').2
  rwa [box_zero, gram_zero_left4] at h

end Scheme2
end AuxiliaryTheory.CoordinateModels
