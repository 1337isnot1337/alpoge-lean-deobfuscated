/- Reading edition
Separates even and odd digit indices, describes renamings under even–odd shears, and
proves shear compatibility and Gram additivity for box sums and base vectors, yielding
admissible extensions.
-/

module

public import P.PrimeCoordinates.M.MixedLiftSubmoduleGramIdentities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j d : ℕ}

namespace MixedLift
theorem digitIndex_even_ne_odd (q l l' : ℕ) : digitIndex q (evenEmbedding l) ≠ digitIndex q (oddEmbedding l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem odd_digit_not_mem_initial {q : ℕ} (l : ℕ) : digitIndex q (oddEmbedding l) ∉ initialCoordSet q evenEmbedding d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  digitIndex_even_ne_odd q l' l e
omit [Fact p.Prime] in
theorem rename_evenOddShear {σ : RenamingGroup} (hσ : IsEvenOddShear p j d σ) {a : LevelVector p j} (ha : a.support ⊆ Finset.range d) :
    rename2 σ (evenLinearForm a) = (fun ω => evenLinearForm a ω + tripleForm _ oddEmbedding a ω) ∧ rename2 σ (tripleForm _ oddEmbedding a) = tripleForm _ oddEmbedding a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem indep_basis_of_not_mem {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (evenLinearForm (basisVector a : LevelVector p j)) (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) :=
  indep_of_disjoint_supports (tripleForm_dependsOn_image evenEmbedding (s := {a}) Finsupp.support_single_subset) (restrict_dependsOn _)
    (pairIndexImage_disjoint (by simpa using ha))
theorem exists_indicator_finsupp (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G) {g : LinearGroup p j}
omit h hG in
theorem isShearCompatible_of_invariant {β : ℕ →₀ ℝ} {u : W.M.F} (hu : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) u)
    (hσ : ∀ σ, IsEvenOddShear p j d σ → σ • (u ⊞₂ signedCoordinateSum W oddEmbedding g β) = u ⊞₂ signedCoordinateSum W oddEmbedding g β) : IsShearCompatible d g β u :=
  ⟨⟨_, hu, odd_digit_not_mem_initial⟩, hu.eval_pairing_cancels, hσ⟩
include h hG
theorem shearCompatible_single_gram (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    IsShearCompatible d g (Finsupp.single i 1) (point2 G c (evenLinearForm (survives g i))) ∧
      pairing2 (hasOppositePairs G d) (point2 G c (evenLinearForm (survives g i))) = pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g (Finsupp.single i 1)) := by
  have theta : ∀ ι, signedCoordinateSum W ι g (Finsupp.single i 1) = partitionValue W (tripleForm _ ι (survives g i)) := fun ι => by
    rw [signedCoordinateSum_indicator ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], finsetBoxSum_singleton]
  have u := generator_form_nondegenerate g i
  have u' := nondegenerate_tripleForm_survives oddEmbedding g i
  have dep := fun ι => linear_form_dependsOn_initial ι (hg.2 i hi)
  refine ⟨isShearCompatible_of_invariant ((mixed_lift_polar_and_fixed h hG u).2.supported_on_of_depends_on (dep evenEmbedding)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (evenLinearForm (survives g i)) (tripleForm _ oddEmbedding (survives g i)) := indep_of_disjoint_supports (dep evenEmbedding) (dep oddEmbedding)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact odd_digit_not_mem_initial l')
    rw [theta, smul_box2, (mixed_lift_symmetric h hG).eqv σ _ u, smul_partitionElement σ u'.1, (rename_evenOddShear hσ (hg.2 i hi)).1,
      (rename_evenOddShear hσ (hg.2 i hi)).2]
    exact mixed_lift_le_partition h hG _ _ (nondegenerate_pair_iff.2 ⟨u, u', ind⟩)
  · have prod := fun y => finsetBoxSum_box_single_of_indep (Z := fun i => evenLinearForm (survives g i)) (generator_forms_independent g (Finset.range d))
      (fun i _ => mixed_lift_polar_and_fixed (c := i ∈ (∅ : Finset ℕ)) h hG (generator_form_nondegenerate g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, hasOppositePairs_eq_of_supported h hG hg, generator_sum_eq_mixed_lift_sum, (prod _ (pointToModel_pair_compat h hG u)).1, (prod _ (fixed_polar_compat_partitionElement u (mixed_lift_polar_and_fixed h hG u))).1,
      gram_pointToModel_pair h hG u, gram_pointToModel_partition h hG u]
    simp
theorem shearCompatible_boxSum_gram (hg : finitaryLinearGroup.Support2 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : IsShearCompatible d g β (coneSum s fun i => point2 G (c i) (evenLinearForm (survives g i))) ∧
      pairing2 (hasOppositePairs G d) (coneSum s fun i => point2 G (c i) (evenLinearForm (survives g i))) = pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [signedCoordinateSum_indicator evenEmbedding g hβ, finsetBoxSum_empty, finsetBoxSum_empty]
    refine ⟨isShearCompatible_of_invariant (supported_on_closed_subcone _).1.zero fun σ _ => ?_, rfl⟩
    rw [signedCoordinateSum_indicator oddEmbedding g hβ, finsetBoxSum_empty, box_zero, action_zero]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := exists_indicator_finsupp s
    have hs' := (Finset.subset_insert a s).trans hs
    have hAtA := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := shearCompatible_single_gram h hG hg (Finset.mem_range.1 hAtA) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := box_preserves_gram_equality h hG hg (Finsupp.support_single_subset.trans (by simpa using hAtA)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(generator_mixed_lift_family h hG g _ c).insert2 ha, e]
    exact ⟨this.1, this.2.1⟩
theorem shearCompatible_base_of_le {ExpansionTermIndex : Submodule (ZMod p) (CoordSpace p)} (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    IsShearCompatible d' g β (subspaceLiftSum G ExpansionTermIndex d) ∧ pairing2 (hasOppositePairs G d') (subspaceLiftSum G ExpansionTermIndex d) = pairing2 (hasOppositePairs G d') (signedCoordinateSum W evenEmbedding g β) := by
  obtain ⟨k, s, ha⟩ := exists_adapted_basis (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, signedCoordinateSum W ι g β = signedCoordinateSum W ι k β := fun ι => by
    rw [signedCoordinateSum_indicator ι g hβ', signedCoordinateSum_indicator ι k hβ', ← initialCoordSet_partition_eq_boxSum ι hg, ← initialCoordSet_partition_eq_boxSum ι ha.1]
  rw [submodule_value_eq_generator_sum h hG ha, IsShearCompatible, theta, theta]
  exact shearCompatible_boxSum_gram h hG (supportedOn_mono2 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {ExpansionTermIndex subspace : Submodule (ZMod p) (CoordSpace p)}
include h hG
theorem shearCompatible_base (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    IsShearCompatible d g β (subspaceLiftSum G ExpansionTermIndex d) ∧ pairing2 (hasOppositePairs G d) (subspaceLiftSum G ExpansionTermIndex d) = pairing2 (hasOppositePairs G d) (signedCoordinateSum W evenEmbedding g β) :=
  shearCompatible_base_of_le h hG hB hg hβ le_rfl
theorem gram_pairs_add_base (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d) (hB' : subspace ≤ firstCoordsSubmodule p d) :
    pairing2 (hasOppositePairs G d) (subspaceLiftSum G ExpansionTermIndex d ⊞₂ subspaceLiftSum G subspace d) = pairing2 (hasOppositePairs G d) (subspaceLiftSum G ExpansionTermIndex d) + pairing2 (hasOppositePairs G d) (subspaceLiftSum G subspace d) := by
  obtain ⟨β, supp, hβ⟩ := exists_indicator_finsupp (Finset.range d)
  obtain ⟨p₁, i₁⟩ := shearCompatible_base h hG hB (exists_pair_consistency_factorization d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := shearCompatible_base h hG hB' (exists_pair_consistency_factorization d) β (by simpa using hβ)
  exact (box_preserves_gram_equality h hG (exists_pair_consistency_factorization d) supp supp p₁ p₂ i₁ i₂).2.2

theorem admissibleExtension_base {d₀ : ℕ} (hB : ExpansionTermIndex ≤ firstCoordsSubmodule p d₀) : IsAdmissibleExtension (hasOppositePairs G) (subspaceLiftSum G ExpansionTermIndex) := by
  refine admissible_of_eventual_measure_eq (y := subspaceLiftSum G ExpansionTermIndex d₀) (y' := hasOppositePairs G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (coordinate_space_mono hd)
    have mem := mixed_lift_polar_and_fixed (c := False) h hG (generator_form_nondegenerate 1 d)
    rw [mixed_lift_of_false G not_false] at mem
    have zero : ∀ y : W.M.F, Invariant2 (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) y → pairing2 (G.up (j + 1) (evenLinearForm (basisVector d))) y = 0 :=
      fun y => gram_eq_zero_of_indep (indep_basis_of_not_mem Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (submoduleValue_polar_fixed_gram_nonneg h hG hd').2.1
    have f₂ := (submoduleValue_polar_fixed_gram_nonneg h hG (bot_le (a := firstCoordsSubmodule p d))).2.1
    rw [← ih, ← submoduleValue_bot h hG, ← submoduleValue_bot h hG, submoduleValue_succ h hG hd', submoduleValue_succ h hG bot_le]
    refine difference_measure_of_additivity _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ f₂), add_zero]
theorem admissibleExtension_growthSum_erase (g : LinearGroup p j) (i : ℕ) : IsAdmissibleExtension (hasOppositePairs G) fun d => transformedGrowthSum G g ((Finset.range d).erase i) := by
  refine admissible_of_eventual_measure_eq (y := 0) (y' := G.up (j + 1) (evenLinearForm (survives g i))) ?_
  filter_upwards [finitaryLinearGroup.eventually_supportedOn g, eventually_gt_atTop i] with d hg hi
  rw [hasOppositePairs_eq_of_supported h hG hg, generator_sum_eq_mixed_lift_sum, (generator_mixed_lift_family h hG g _ _).erase (Finset.mem_range.2 hi),
    ← difference_measure_of_additivity (transformedGrowthSum G g ((Finset.range d).erase i)) 0 _ (by simp), zero_box]
  rfl

end AuxiliaryTheory.PrimeCoordinates
