/- Reading edition
Defines block sums of profiles over finite index sets and computes their masses and block
Gram pairings, showing cone Gram pairings reduce to diagonal sums over shared indices and
are nonnegative.
-/

module

public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
public import P.ZeroEstimates.I.IndependentFiniteComplement
public import P.ZeroEstimates.P.ProjectiveProfileGramEstimates

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace ZetaTheory.RealizationSystem.BlockSumGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZeroEstimates

def intStep {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) : ℕ → ℝ → ℝ≥0 := ∑ l ∈ C, a (l, τ)

theorem intStep_apply {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) (C : Finset κ) (τ : T) (m : ℕ) (μ : ℝ) :
    intStep a C τ m μ = ∑ l ∈ C, a (l, τ) m μ := by
  simp [intStep, Finset.sum_apply]

theorem intStep_mono2 {κ T : Type} (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : C ⊆ C') (τ : T) (m : ℕ)
    (μ : ℝ) : intStep a C τ m μ ≤ intStep a C' τ m μ := by
  rw [intStep_apply, intStep_apply]
  exact Finset.sum_le_sum_of_subset h

theorem intStep_union {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) {C C' : Finset κ} (h : Disjoint C C')
    (τ : T) : intStep a (C ∪ C') τ = intStep a C τ + intStep a C' τ := by
  simp only [intStep]
  exact Finset.sum_union h

theorem is_decreasing_profile_int_step {n : ℕ} {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i))
    (C : Finset κ) (τ : T) : IsDecreasingProfile n (intStep a C τ) := by
  unfold intStep
  induction C using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  | insert k s hk ih =>
    rw [Finset.sum_insert hk]
    obtain ⟨h1, ⟨A, hA⟩, h3, h4⟩ := ha (k, τ)
    obtain ⟨g1, ⟨B, hB⟩, hgLeft, hgRight⟩ := ih
    refine ⟨fun m => (h1 m).add (g1 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
      fun m μ => add_le_add (h3 m μ) (hgLeft m μ), fun m hm => ?_⟩
    rw [Pi.add_apply, h4 m hm, hgRight m hm, add_zero]

theorem nondegenerate_coord_family {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {Y : SampleDomain → σ → ZMod m}
    (h : Uniform2 Y) (α : σ) : Uniform2 fun ω => Y ω α :=
  ((nondegenerate_family_iff (E := fun α ω => Y ω α)).1 h).1 α

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

include S in
theorem blockGram_zero_left [NeZero (p ^ n)] {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {c : ℕ → ℝ → ℝ≥0}
    (hc : IsDecreasingProfile n c) : ZeroEstimates.Cone.blockMinGram p n 0 c = 0 := by
  have h0 : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rw [← ZeroEstimates.Cone.gram_layered_digit_sum S h0 hc hE, ZeroEstimates.Cone.layered_digit_sum_zero S hE, gram_zero_left4]

include S in
theorem blockGram_intStep_left [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, IsDecreasingProfile n (a i)) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (C : Finset κ) (τ : T)
    {c : ℕ → ℝ → ℝ≥0} (hc : IsDecreasingProfile n c) :
    ZeroEstimates.Cone.blockMinGram p n (intStep a C τ) c = ∑ l ∈ C, ZeroEstimates.Cone.blockMinGram p n (a (l, τ)) c := by
  induction C using Finset.induction_on with
  | empty => simpa [intStep] using blockGram_zero_left S hE hc
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have h := ZeroEstimates.block_min_gram_add_left (p := p) (ha (k, τ)) (is_decreasing_profile_int_step a ha s τ) hc
    have he : intStep a (insert k s) τ = fun i μ => a (k, τ) i μ + intStep a s τ i μ := by
      funext i μ
      simp [intStep, Finset.sum_insert hk, Finset.sum_apply]
    rw [he]
    exact h

include S in
theorem blockGram_intStep_intStep [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, IsDecreasingProfile n (a i)) (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram p n (a (k, τ)) (a (l, τ)) = 0)
    {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (C C' : Finset κ) (τ : T) :
    ZeroEstimates.Cone.blockMinGram p n (intStep a C τ) (intStep a C' τ) = ∑ l ∈ C ∩ C', ZeroEstimates.Cone.blockMinGram p n (a (l, τ)) (a (l, τ)) := by
  rw [blockGram_intStep_left S a ha hE C τ (is_decreasing_profile_int_step a ha C' τ), ← Finset.sum_ite_mem]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ZeroEstimates.block_min_gram_comm, blockGram_intStep_left S a ha hE C' τ (ha (l, τ))]
  split_ifs with h
  · exact Finset.sum_eq_single_of_mem l h fun l' _ hlNe => hUniformExists l' l τ hlNe
  · exact Finset.sum_eq_zero fun l' hl' => hUniformExists l' l τ fun e => h (e ▸ hl')

theorem gram_cone_intStep [NeZero (p ^ n)] {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] [DecidableEq T]
    (a : κ × T → ℕ → ℝ → ℝ≥0) (ha : ∀ i, IsDecreasingProfile n (a i))
    (hUniformExists : ∀ k l τ, k ≠ l → ZeroEstimates.Cone.blockMinGram p n (a (k, τ)) (a (l, τ)) = 0)
    {E : T → SampleDomain → ZMod (p ^ n)} (hE : ∀ τ, Uniform2 (E τ)) {Y : SampleDomain → κ × T → ZMod (p ^ n)} (hY : Uniform2 Y)
    (C C' : κ × T → Finset κ) :
    pairing2 (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (C α) α.2) Y) (ZeroEstimates.Cone.coneSum2 S n (fun α => intStep a (C' α) α.2) Y) =
      ∑ α : κ × T, ∑ l ∈ C α ∩ C' α, ZeroEstimates.Cone.blockMinGram p n (a (l, α.2)) (a (l, α.2)) := by
  rw [ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S (fun α => is_decreasing_profile_int_step a ha _ _) (fun α => is_decreasing_profile_int_step a ha _ _) hY]
  exact Finset.sum_congr rfl fun α _ => blockGram_intStep_intStep S a ha hUniformExists (hE α.2) _ _ _

include S in
theorem mass_intStep [NeZero (p ^ n)] {κ T : Type} [DecidableEq κ] (a : κ × T → ℕ → ℝ → ℝ≥0)
    (ha : ∀ i, IsDecreasingProfile n (a i)) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (C : Finset κ) (τ : T) :
    ZeroEstimates.Cone.mass2 p n (intStep a C τ) = ∑ l ∈ C, ZeroEstimates.Cone.mass2 p n (a (l, τ)) := by
  induction C using Finset.induction_on with
  | empty =>
    have h0 : intStep a (∅ : Finset κ) τ = 0 := by simp [intStep]
    rw [Finset.sum_empty, ← ZeroEstimates.Cone.gram_partition_layered_sum_eq_mass S (is_decreasing_profile_int_step a ha ∅ τ) hE, h0, ZeroEstimates.Cone.layered_digit_sum_zero S hE, inner_zero_right2]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, ← ih]
    have hx := ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (ha (k, τ))
    have hy := ZeroEstimates.Cone.equivariant_polar_layered_digit_sum S (is_decreasing_profile_int_step a ha s τ)
    have he : intStep a (insert k s) τ = a (k, τ) + intStep a s τ := by simp [intStep, Finset.sum_insert hk]
    rw [← ZeroEstimates.Cone.gram_partition_layered_sum_eq_mass S (is_decreasing_profile_int_step a ha _ τ) hE, he, ZeroEstimates.Cone.weighted_sum_add S (ha _) (is_decreasing_profile_int_step a ha s τ) hE,
      ← ZeroEstimates.Cone.gram_partition_layered_sum_eq_mass S (ha (k, τ)) hE, ← ZeroEstimates.Cone.gram_partition_layered_sum_eq_mass S (is_decreasing_profile_int_step a ha s τ) hE]
    have h2 := (ZeroEstimates.Cone.foldr_add_fixed_and_gram_sum hE id [layeredDigitSum S n (a (k, τ)) E, layeredDigitSum S n (intStep a s τ) E] (by
      intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      exacts [hx.eqv.perm_apply_eq_of_fixes_torsion hE, hy.eqv.perm_apply_eq_of_fixes_torsion hE])).2
    simpa using h2

theorem gram_partition_digitSum [NeZero (p ^ n)] {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Uniform2 Z)
    {c : ℕ → ℝ → ℝ≥0} (hc : IsDecreasingProfile n c) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (hIndepPairZ : determinedBy E Z) :
    pairing2 (partitionValue W Z) (layeredDigitSum S n c E) = ZeroEstimates.Cone.mass2 p n c := by
  obtain ⟨m, Y, hConeWitness, h1, h2⟩ := ZeroEstimates.Cone.exists_independent_refinement hDataZ hE hIndepPairZ
  rw [partitionElement_eq_of_refines h2 h1]
  exact ZeroEstimates.Cone.gram_indep_pair_layered_sum_eq_mass S hc hE hConeWitness

theorem gram_cone_nonneg [NeZero (p ^ n)] {σ : Type} [Fintype σ] [DecidableEq σ] {A B : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, IsDecreasingProfile n (A α)) (hB : ∀ α, IsDecreasingProfile n (B α)) {Y Y' : SampleDomain → σ → ZMod (p ^ n)} (hY : Uniform2 Y)
    (hY' : Uniform2 Y') : 0 ≤ pairing2 (ZeroEstimates.Cone.coneSum2 S n A Y) (ZeroEstimates.Cone.coneSum2 S n B Y') := by
  have hP : FixedByFiniteCoordStabilizer (ZeroEstimates.Cone.coneSum2 S n A Y) := (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S hA hY).fixed_by_finite_coord_stabilizer hY.1
  show 0 ≤ pairing2 _ (coneSum Finset.univ fun α => layeredDigitSum S n (B α) fun ω => Y' ω α)
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum (ZeroEstimates.Cone.coneSum2 S n A Y) Finset.univ
    fun α => layeredDigitSum S n (B α) fun ω => Y' ω α)
  rw [inner_comm]
  exact ZeroEstimates.Cone.gram_layered_digit_sum_nonneg S (hB α) (nondegenerate_coord_family hY' α) hP

theorem sum_eq_card_mul_sum {κ T : Type} [Fintype κ] [DecidableEq κ] [Fintype T] (k : κ) (f : T → ℝ) :
    ∑ α : κ × T, (if α.1 = k then 0 else f α.2) + ∑ τ, f τ = (Fintype.card κ : ℝ) * ∑ τ, f τ := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ i : κ, ∑ τ, (if i = k then (0 : ℝ) else f τ) = (∑ τ, f τ) - if i = k then ∑ τ, f τ else 0 := by
    intro i
    split_ifs <;> simp
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

end ZetaTheory.RealizationSystem.BlockSumGram
