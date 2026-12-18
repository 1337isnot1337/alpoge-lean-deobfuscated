/- Reading edition
Separates even and odd digit indices and shows that shears preserve the relevant
coordinates. Various lifted sums are shown to be shear compatible with matching Gram
pairings, giving admissible extensions.
-/

module

public import P.PrimeCoordinates.M.MixedLiftSumsAndSubspacePairingsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j d : ℕ}

namespace MixedLift
theorem digitIndex_even_ne_odd (q l l' : ℕ) : digitIndex q (evenEmbedding l) ≠ digitIndex q (oddEmbedding l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem odd_digit_not_mem_initial {q : ℕ} (l : ℕ) : digitIndex q (oddEmbedding l) ∉ initialCoordSet q evenEmbedding d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact digitIndex_even_ne_odd q m l e
omit [Fact p.Prime] in
theorem rename_evenOddShear {σ : RenamingGroup} (hσ : IsEvenOddShear p j d σ) {a : LevelVector p j} (ha : a.support ⊆ Finset.range d) :
    rename2 σ (evenLinearForm a) = (fun ω => evenLinearForm a ω + tripleForm _ oddEmbedding a ω) ∧ rename2 σ (tripleForm _ oddEmbedding a) = tripleForm _ oddEmbedding a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [rename2, tripleForm, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem indep_basis_of_not_mem {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (evenLinearForm (basisVector a : LevelVector p j)) (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) := by
  exact indep_of_disjoint_supports (tripleForm_dependsOn_image evenEmbedding Finsupp.support_single_subset) (restrict_dependsOn _)
    (pairIndexImage_disjoint (Finset.disjoint_singleton_left.2 ha))
theorem exists_indicator_finsupp (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {g : LinearGroup p j}
omit h hG in
theorem isShearCompatible_of_invariant {β : ℕ →₀ ℝ} {u : W.M.F} (hu : SupportedOn (initialCoordSet (p ^ (j + 1)) evenEmbedding d) u)
    (hσ : ∀ σ, IsEvenOddShear p j d σ → σ • (u ⊞₂ weightedBoxSum W oddEmbedding g β) = u ⊞₂ weightedBoxSum W oddEmbedding g β) :
    IsShearCompatible d g β u := by
  exact ⟨⟨_, hu, fun l => odd_digit_not_mem_initial l⟩, hu.eval_pairing_cancels, hσ⟩
include h hG
theorem shearCompatible_single_gram (hg : finitaryLinearGroup.Support2 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    IsShearCompatible d g (Finsupp.single i 1) (point2 G c (evenLinearForm (survives g i))) ∧
      pairing2 (truncatedSum G d) (point2 G c (evenLinearForm (survives g i))) = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := nondegenerate_tripleForm_survives evenEmbedding g i
  have exceptionRateNNReal (ι : ℕ ↪ ℕ) : weightedBoxSum W ι g (.single i 1) = partitionValue W (tripleForm _ ι (survives g i)) := by
    rw [signedCoordinateSum_indicator ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      MixedLift.finsetBoxSum_singleton]
  have e (y) (hy : PolarFixedPair (evenLinearForm (survives g i)) (point2 G (i ∈ (∅ : Finset ℕ)) (evenLinearForm (survives g i))) y) :
      pairing2 (truncatedSum G d) y = pairing2 (point2 G (i ∈ (∅ : Finset ℕ)) (evenLinearForm (survives g i))) y := by
    rw [hasOppositePairs_eq_of_supported h hG hg, generator_sum_eq_mixed_lift_sum]
    exact (finsetBoxSum_box_single_of_indep (Z := fun l => evenLinearForm (survives g l)) (generator_forms_independent g _)
      (fun l _ => point_to_model_spec (c := l ∈ (∅ : Finset ℕ)) h hG (nondegenerate_tripleForm_survives evenEmbedding g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨isShearCompatible_of_invariant ((point_to_model_spec h hG hL).2.supported_on_of_depends_on (linear_form_dependsOn_initial evenEmbedding sup)) fun σ hσ => ?_, ?_⟩
  · have := rename_evenOddShear hσ sup
    rw [exceptionRateNNReal, smul_box2, (mixed_lift_symmetric (c := c) h hG).eqv σ _ hL, smul_partitionElement σ (nondegenerate_tripleForm_survives oddEmbedding g i).1, this.1,
      this.2]
    exact mixed_lift_le_partition h hG _ _ (nondegenerate_pair_iff.2 ⟨hL, nondegenerate_tripleForm_survives oddEmbedding g i, indep_of_disjoint_supports
      (linear_form_dependsOn_initial evenEmbedding sup) (linear_form_dependsOn_initial oddEmbedding sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ odd_digit_not_mem_initial l)⟩)
  · rw [exceptionRateNNReal, e _ (pointToModel_pair_compat h hG hL), e _ (fixed_polar_compat_partitionElement hL (point_to_model_spec h hG hL))]
    simp [gram_pointToModel_pair h hG hL, gram_pointToModel_partition h hG hL]
theorem shearCompatible_boxSum_gram (hg : finitaryLinearGroup.Support2 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    IsShearCompatible d g β (coneSum s fun i => point2 G (c i) (evenLinearForm (survives g i))) ∧
      pairing2 (truncatedSum G d) (coneSum s fun i => point2 G (c i) (evenLinearForm (survives g i))) = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : weightedBoxSum W ι g 0 = 0 := MixedLift.finsetBoxSum_empty _
    rw [Finset.sum_empty, MixedLift.finsetBoxSum_empty, t0]
    exact ⟨isShearCompatible_of_invariant (supported_on_closed_subcone _).1.zero fun σ _ => by rw [t0, zero_box, action_zero], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := shearCompatible_single_gram h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (generator_mixed_lift_family h hG g _ c).insert2 ha]
    exact (box_preserves_gram_equality h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem shearCompatible_base_of_le {baseSubmodule : Submodule (ZMod p) (CoordSpace p)} (hB : baseSubmodule ≤ firstCoordsSubmodule p d) (hg : finitaryLinearGroup.Support2 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    IsShearCompatible d' g β (subspaceLiftSum G baseSubmodule d) ∧ pairing2 (truncatedSum G d') (subspaceLiftSum G baseSubmodule d) = pairing2 (truncatedSum G d') (weightedBoxSum W evenEmbedding g β) := by
  obtain ⟨g', s, ha⟩ := exists_adapted_basis (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have exceptionRateNNReal (ι) : weightedBoxSum W ι g' β = weightedBoxSum W ι g β := by
    rw [signedCoordinateSum_indicator ι g' hβ', signedCoordinateSum_indicator ι g hβ', ← initialCoordSet_partition_eq_boxSum ι ha.1, ← initialCoordSet_partition_eq_boxSum ι hg]
  obtain ⟨hp, e⟩ := shearCompatible_boxSum_gram h hG (supportedOn_mono2 ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [submodule_value_eq_generator_sum h hG ha, generator_sum_eq_mixed_lift_sum]
  refine ⟨?_, e.trans (by rw [exceptionRateNNReal])⟩
  unfold IsShearCompatible at hp ⊢
  rwa [← exceptionRateNNReal]
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : WindowParameterBounds p η l) {G : LevelFunction W j} (hG : Good D η l j G)
  {baseSubmodule otherSubmodule : Submodule (ZMod p) (CoordSpace p)}
include h hG
theorem shearCompatible_base (hB : baseSubmodule ≤ firstCoordsSubmodule p d) {g : LinearGroup p j} (hg : finitaryLinearGroup.Support2 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    IsShearCompatible d g β (subspaceLiftSum G baseSubmodule d) ∧ pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d) = pairing2 (truncatedSum G d) (weightedBoxSum W evenEmbedding g β) := by
  exact shearCompatible_base_of_le h hG hB hg hβ le_rfl
theorem gram_pairs_add_base (hB : baseSubmodule ≤ firstCoordsSubmodule p d) (hB' : otherSubmodule ≤ firstCoordsSubmodule p d) :
    pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d ⊞₂ subspaceLiftSum G otherSubmodule d) = pairing2 (truncatedSum G d) (subspaceLiftSum G baseSubmodule d) + pairing2 (truncatedSum G d) (subspaceLiftSum G otherSubmodule d) := by
  obtain ⟨β, hs, hβ⟩ := exists_indicator_finsupp (Finset.range d)
  have u (B) (hB : B ≤ firstCoordsSubmodule p d) := shearCompatible_base h hG hB (one_supported_in_range d) β fun i => by simpa using hβ i
  exact (box_preserves_gram_equality h hG (one_supported_in_range d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem admissibleExtension_base {d₀ : ℕ} (hB : baseSubmodule ≤ firstCoordsSubmodule p d₀) : IsAdmissibleExtension (truncatedSum G) (subspaceLiftSum G baseSubmodule) := by
  refine admissible_of_eventual_measure_eq (y := subspaceLiftSum G baseSubmodule d₀) (y' := truncatedSum G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hBTrans := hB.trans (coordinate_space_mono hd)
    have hw := point_to_model_spec (c := False) (L := evenLinearForm (basisVector d)) h hG (nondegenerate_of_nonzero_reduction (by simp [reduce_coeffs_basis]))
    rw [mixed_lift_of_false G not_false] at hw
    have hGramAux := (submoduleValue_polar_fixed_gram_nonneg h hG hBTrans).2.1
    have hBotGramAux := (submoduleValue_polar_fixed_gram_nonneg h hG (bot_le (a := firstCoordsSubmodule p d))).2.1
    rw [submoduleValue_succ h hG hBTrans, ← submoduleValue_bot h hG, submoduleValue_succ h hG bot_le, difference_measure_of_additivity _ _ _ (by
      rw [gram_eq_zero_of_indep (indep_basis_of_not_mem (by simp)) hw.1 hw.2 hGramAux, gram_eq_zero_of_indep (indep_basis_of_not_mem (by simp)) hw.1 hw.2 hBotGramAux,
        gram_eq_zero_of_indep (indep_basis_of_not_mem (by simp)) hw.1 hw.2 ((stabilizer_fixed_closed_subcone _).1.box _ hGramAux _ hBotGramAux), add_zero]),
      submoduleValue_bot h hG, ih]
theorem admissibleExtension_growthSum_erase (g : LinearGroup p j) (i : ℕ) : IsAdmissibleExtension (truncatedSum G) fun d => ExpansionWitness G g ((Finset.range d).erase i) := by
  apply admissible_of_eventual_measure_eq
  filter_upwards [eventually_fixed_and_eq_generatorSum h hG g, eventually_gt_atTop i] with d hd hi
  have fl : HasCommonFlatCone (Finset.range d) fun l => G.up (j + 1) (evenLinearForm (survives g l)) :=
    generator_mixed_lift_family h hG g _ fun _ => False
  rw [hd.2, ExpansionWitness, ExpansionWitness, fl.erase (Finset.mem_range.2 hi)]
  simpa using difference_measure_of_additivity _ 0 _ (by simp)
end AuxiliaryTheory.PrimeCoordinates
