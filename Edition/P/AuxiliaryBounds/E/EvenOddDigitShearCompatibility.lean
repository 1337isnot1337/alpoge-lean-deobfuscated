/- Reading edition
Uses even and odd digit embeddings to prove shear compatibility of indicator sums and
subspace lift sums. Gives Gram identities with opposite pairs, additivity, and admissible
extension properties in the dimension parameter.
-/

module

public import P.AuxiliaryBounds.M.MixedLiftSubspaceGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (IsAdmissibleExtension admissible_of_eventual_measure_eq supported_on_closed_subcone linear_form_dependsOn_initial difference_measure_of_additivity)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
export _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift (finsetBoxSum_empty finsetBoxSum_singleton)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.MixedLift
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j d : ℕ}

namespace MixedLift
open _root_.AuxiliaryTheory.PrimeCoordinates.MixedLift
theorem even_digit_index_ne_odd_digit_index (q l l' : ℕ) : digitIndex q (evenEmbedding l) ≠ digitIndex q (oddEmbedding l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem odd_digit_index_not_mem_initial_even_coords {q : ℕ} (l : ℕ) : digitIndex q (oddEmbedding l) ∉ initialCoordSet q evenEmbedding d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact even_digit_index_ne_odd_digit_index q m l e
omit [Fact p.Prime] in
theorem rename_even_odd_forms_of_shear {σ : RenamingGroup} (hσ : IsInitialShear p j d σ) {a : PrimePowerCoordSpace p j} (ha : a.support ⊆ Finset.range d) :
    rename2 σ (evenForm a) = (fun ω => evenForm a ω + tripleForm _ oddEmbedding a ω) ∧ rename2 σ (tripleForm _ oddEmbedding a) = tripleForm _ oddEmbedding a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [rename2, tripleForm, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem indep_evenLinearForm_basisVector {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (evenForm (basisVector a : PrimePowerCoordSpace p j)) (restrictTo (digitIndices (p ^ (j + 1)) evenEmbedding t)) := by
  exact indep_of_disjoint_supports (triple_form_depends_on_digit_indices evenEmbedding Finsupp.support_single_subset) (restrict_dependsOn _)
    (disjoint_digit_indices (Finset.disjoint_singleton_left.2 ha))
theorem exists_finsupp_indicator (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)
  {g : LinearGroup p j}
omit h hG in
theorem shear_compatible_of_supported_and_fixed {β : ℕ →₀ ℝ} {u : W.M.F} (hu : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) u)
    (hσ : ∀ σ, IsInitialShear p j d σ → σ • (u ⊞₂ weightedBoxSum W oddEmbedding g β) = u ⊞₂ weightedBoxSum W oddEmbedding g β) :
    IsShearInvariantLift d g β u := by
  exact ⟨⟨_, hu, fun l => odd_digit_index_not_mem_initial_even_coords l⟩, hu.eval_pairing_cancels, hσ⟩
include h hG
theorem shear_compatible_single (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    IsShearInvariantLift d g (Finsupp.single i 1) (point2 G c (evenForm (basisImage g i))) ∧
      pairing2 (initialLiftSum G d) (point2 G c (evenForm (basisImage g i))) = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := nondegenerate_triple_form_survives evenEmbedding g i
  have exceptionRateNNReal (ι : ℕ ↪ ℕ) : weightedBoxSum W ι g (.single i 1) = partitionValue W (tripleForm _ ι (basisImage g i)) := by
    rw [signed_coordinate_sum_indicator ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      MixedLift.finsetBoxSum_singleton]
  have e (y) (hy : PolarFixedPair (evenForm (basisImage g i)) (point2 G (i ∈ (∅ : Finset ℕ)) (evenForm (basisImage g i))) y) :
      pairing2 (initialLiftSum G d) y = pairing2 (point2 G (i ∈ (∅ : Finset ℕ)) (evenForm (basisImage g i))) y := by
    rw [growth_sum_eq_mixed_lift_sum_empty h hG hg, mixed_lift_sum_eq_box_sum_range]
    exact (finsetBoxSum_box_single_of_indep (Z := fun l => evenForm (basisImage g l)) (independent_survives g _)
      (fun l _ => point_to_model_polar_and_fixed (c := l ∈ (∅ : Finset ℕ)) h hG (nondegenerate_triple_form_survives evenEmbedding g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨shear_compatible_of_supported_and_fixed ((point_to_model_polar_and_fixed h hG hL).2.supported_on_of_depends_on (linear_form_dependsOn_initial evenEmbedding sup)) fun σ hσ => ?_, ?_⟩
  · have := rename_even_odd_forms_of_shear hσ sup
    rw [exceptionRateNNReal, smul_box2, (equivariant_polar_family_point_to_model (c := c) h hG).eqv σ _ hL, smul_partitionElement σ (nondegenerate_triple_form_survives oddEmbedding g i).1, this.1,
      this.2]
    exact point_to_model_le_partition_element h hG _ _ (nondegenerate_pair_iff.2 ⟨hL, nondegenerate_triple_form_survives oddEmbedding g i, indep_of_disjoint_supports
      (linear_form_dependsOn_initial evenEmbedding sup) (linear_form_dependsOn_initial oddEmbedding sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ odd_digit_index_not_mem_initial_even_coords l)⟩)
  · rw [exceptionRateNNReal, e _ (polar_fixed_pair_point_to_model h hG hL), e _ (polar_fixed_pair_partition_element hL (point_to_model_polar_and_fixed h hG hL))]
    simp [gram_point_to_model_point_to_model h hG hL, gram_point_to_model_partition_element h hG hL]
theorem shear_compatible_box_sum_and_gram (hg : finitaryLinearGroup.Support2 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    IsShearInvariantLift d g β (coneSum s fun i => point2 G (c i) (evenForm (basisImage g i))) ∧
      pairing2 (initialLiftSum G d) (coneSum s fun i => point2 G (c i) (evenForm (basisImage g i))) = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : weightedBoxSum W ι g 0 = 0 := MixedLift.finsetBoxSum_empty _
    rw [Finset.sum_empty, MixedLift.finsetBoxSum_empty, t0]
    exact ⟨shear_compatible_of_supported_and_fixed (supported_on_closed_subcone _).1.zero fun σ _ => by rw [t0, zero_box, action_zero], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := shear_compatible_single h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (has_common_flat_cone_point_to_model h hG g _ c).insert2 ha]
    exact (shear_compatible_box_add h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem subspace_lift_sum_shear_compatible_and_gram_eq {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} (hB : baseSubmodule ≤ initialCoordSubspace p d) (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    IsShearInvariantLift d' g β (levelContribution G baseSubmodule d) ∧ pairing2 (initialLiftSum G d') (levelContribution G baseSubmodule d) = pairing2 (initialLiftSum G d') (weightedBoxSum W evenEmbedding g β) := by
  obtain ⟨g', s, ha⟩ := exists_adapted_basis (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have exceptionRateNNReal (ι) : weightedBoxSum W ι g' β = weightedBoxSum W ι g β := by
    rw [signed_coordinate_sum_indicator ι g' hβ', signed_coordinate_sum_indicator ι g hβ', ← partition_element_initial_coords_eq_box_sum ι ha.1, ← partition_element_initial_coords_eq_box_sum ι hg]
  obtain ⟨hp, e⟩ := shear_compatible_box_sum_and_gram h hG (supportedOn_mono2 ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [subspace_lift_sum_eq_mixed_basis_lift_sum h hG ha, mixed_lift_sum_eq_box_sum_range]
  refine ⟨?_, e.trans (by rw [exceptionRateNNReal])⟩
  unfold IsShearInvariantLift at hp ⊢
  rwa [← exceptionRateNNReal]
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} (h : WindowBounds p η l) {G : DigitFamily W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)}
include h hG
theorem subspace_lift_shear_compatible_and_gram_eq (hB : baseSubmodule ≤ initialCoordSubspace p d) {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    IsShearInvariantLift d g β (levelContribution G baseSubmodule d) ∧ pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d) = pairing2 (initialLiftSum G d) (weightedBoxSum W evenEmbedding g β) := by
  exact subspace_lift_sum_shear_compatible_and_gram_eq h hG hB hg hβ le_rfl
theorem gram_subspace_lift_sum_add (hB : baseSubmodule ≤ initialCoordSubspace p d) (hB' : otherSubmodule ≤ initialCoordSubspace p d) :
    pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d ⊞₂ levelContribution G otherSubmodule d) = pairing2 (initialLiftSum G d) (levelContribution G baseSubmodule d) + pairing2 (initialLiftSum G d) (levelContribution G otherSubmodule d) := by
  obtain ⟨β, hs, hβ⟩ := exists_finsupp_indicator (Finset.range d)
  have u (B) (hB : B ≤ initialCoordSubspace p d) := subspace_lift_shear_compatible_and_gram_eq h hG hB (one_supported_in_range d) β fun i => by simpa using hβ i
  exact (shear_compatible_box_add h hG (one_supported_in_range d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem admissible_extension_subspace_lift_sum {d₀ : ℕ} (hB : baseSubmodule ≤ initialCoordSubspace p d₀) : IsAdmissibleExtension (initialLiftSum G) (levelContribution G baseSubmodule) := by
  refine admissible_of_eventual_measure_eq (y := levelContribution G baseSubmodule d₀) (y' := initialLiftSum G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hBTrans := hB.trans (firstCoordsSubmodule_mono hd)
    have hw := point_to_model_polar_and_fixed (c := False) (L := evenForm (basisVector d)) h hG (nondegenerate_even_linear_form (by simp [reduce_coeffs_basis]))
    rw [point_to_model_of_not G not_false] at hw
    have hGramAux := (subspace_lift_sum_polar_fixed_gram_nonneg h hG hBTrans).2.1
    have hBotGramAux := (subspace_lift_sum_polar_fixed_gram_nonneg h hG (bot_le (a := initialCoordSubspace p d))).2.1
    rw [subspace_lift_sum_succ h hG hBTrans, ← subspace_lift_sum_bot h hG, subspace_lift_sum_succ h hG bot_le, difference_measure_of_additivity _ _ _ (by
      rw [gram_eq_zero_of_indep (indep_evenLinearForm_basisVector (by simp)) hw.1 hw.2 hGramAux, gram_eq_zero_of_indep (indep_evenLinearForm_basisVector (by simp)) hw.1 hw.2 hBotGramAux,
        gram_eq_zero_of_indep (indep_evenLinearForm_basisVector (by simp)) hw.1 hw.2 ((stabilizer_fixed_closed_subcone _).1.box _ hGramAux _ hBotGramAux), add_zero]),
      subspace_lift_sum_bot h hG, ih]
theorem admissible_extension_growth_sum_erase (g : LinearGroup p j) (i : ℕ) : IsAdmissibleExtension (initialLiftSum G) fun d => basisLiftSum G g ((Finset.range d).erase i) := by
  apply admissible_of_eventual_measure_eq
  filter_upwards [eventually_fixed_and_eq_growth_sum h hG g, eventually_gt_atTop i] with d hd hi
  have fl : HasCommonFlatCone (Finset.range d) fun l => G.up (j + 1) (evenForm (basisImage g l)) :=
    has_common_flat_cone_point_to_model h hG g _ fun _ => False
  rw [hd.2, basisLiftSum, basisLiftSum, fl.erase (Finset.mem_range.2 hi)]
  simpa using difference_measure_of_additivity _ 0 _ (by simp)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
