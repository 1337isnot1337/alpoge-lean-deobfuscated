/- Reading edition
Builds candidate lift vectors from elementary generator data, proves they are fixed,
supported and stable under enlarging index sets, and deduces polarity and eventual
orthogonality of the lift functional.
-/

module

public import P.PrimeCoordinates.M.MixedLiftTailDecomposition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace MixedLift
private def liftCandidate (D : WeightedSupportSystem W) (η l : ℝ) (G : LevelFunction W j) (g : LinearGroup p j) (i : ℕ) (t : Finset ℕ) : W.M.F :=
  (coneSum t (fun a => point2 G (a ≠ i) (evenLinearForm (survives g a))) ⊞₂ coneSum t fun a => tailComplementSum D η l j (evenLinearForm (survives 1 a))) ⊞₂
    indexElement W (pairIndexImage (p ^ (j + 1)) evenEmbedding t)

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G) {g : LinearGroup p j}
  {i : ℕ} {t : Finset ℕ}
include h hG
private theorem liftCandidate_parts_fixed (hg : ∀ a, (survives g a).support ⊆ {a, i}) (hi : i ∈ t) :
    Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum t fun a => point2 G (a ≠ i) (evenLinearForm (survives g a))) ∧
      Invariant2 (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding t)) (coneSum t fun a => tailComplementSum D η l j (evenLinearForm (survives 1 a))) :=
  ⟨(boxSum_pointToModel_polar_and_fixed h hG g t _ fun a ha => (hg a).trans (Finset.insert_subset ha (by simpa using hi))).2,
    (boxSum_tail_polar_fixed h hG 1 t fun _ ha => Finsupp.support_single_subset.trans (by simpa using ha)).2⟩
private theorem liftCandidate_supportedOn (hg : ∀ a, (survives g a).support ⊆ {a, i}) (hi : i ∈ t) :
    SupportedOn (pairIndexImage (p ^ (j + 1)) evenEmbedding t) (liftCandidate D η l G g i t) :=
  have cone := (supported_on_closed_subcone (X := W.M.F) (pairIndexImage (p ^ (j + 1)) evenEmbedding t)).1
  cone.box _ (cone.box _ ((liftCandidate_parts_fixed h hG hg hi).1.supported_on_of_depends_on (restrict_dependsOn _)) _
    ((liftCandidate_parts_fixed h hG hg hi).2.supported_on_of_depends_on (restrict_dependsOn _))) _ (copySupport_neg2 (W := W) _ ▸ copySupport_on_iff2.1 (SignedDigitExpansion.on_top _).2)
private theorem liftCandidate_insert_eq (hg : ∀ a, (survives g a).support ⊆ {a, i}) (hi : i ∈ t) {a : ℕ} (ha : a ∉ t)
    (e : survives g a = basisVector a) : liftCandidate D η l G g i (insert a t) = liftCandidate D η l G g i t := by
  obtain ⟨f₁, f₂⟩ := liftCandidate_parts_fixed h hG hg hi
  have u : Uniform2 (evenLinearForm (basisVector a : LevelVector p j)) := generator_form_nondegenerate 1 a
  have hStepAux2 := tail_relation_prependDigit h hG u
  have flat : HasCommonFlatCone (insert a t) fun a => tailComplementSum D η l j (evenLinearForm (survives 1 a)) :=
    hasCommonFlatCone_of_indep (Z := fun a => evenLinearForm (survives 1 a)) (generator_forms_independent 1 _) fun a _ => tail_inFixedPolar_and_fixed h hG (generator_form_nondegenerate 1 a)
  have top : partitionValue W (evenLinearForm (basisVector a : LevelVector p j)) = partitionValue W (restrictTo (pairIndexImage (p ^ (j + 1)) evenEmbedding {a})) := by
    rw [partitionElement_image_eq_boxSum, finsetBoxSum_singleton, evenLinearForm, linear_form_single_one, ← (singleton_copySupport_is_coord (twice_last_radius_le_twice_total p j) _).top, copySupport_top]
  have names : pairIndexImage (p ^ (j + 1)) evenEmbedding (insert a t) = pairIndexImage (p ^ (j + 1)) evenEmbedding t ∪ pairIndexImage (p ^ (j + 1)) evenEmbedding {a} := by
    rw [← Finset.image_union, Finset.union_comm, ← Finset.insert_eq]
  have hOrthOn := (((stabilizer_fixed_closed_subcone _).1.box _ f₁ _ f₂).supported_on_of_depends_on (restrict_dependsOn _)).mono (names.ge.trans' Finset.subset_union_left)
  have hSwap2 := ((partitionElement_fixedByStabilizer (W := W) ⟨_, restrict_dependsOn _⟩).supported_on_of_depends_on (restrict_dependsOn _)).mono
    (names.ge.trans' Finset.subset_union_right)
  rw [liftCandidate, liftCandidate, (generator_mixed_lift_family h hG g _ (· ≠ i)).insert2 ha, flat.insert2 ha,
    mixed_lift_of_true G (c := a ≠ i) fun e => ha (e ▸ hi), e,
    show survives (1 : LinearGroup p j) a = basisVector a from rfl,
    (indep_product_formulas (indep_basis_of_not_mem ha) hStepAux2.outputNode hStepAux2.hxPrime hStepAux2.box hStepAux2.fix hStepAux2.fix' f₁ f₂).2.2, hG.prepend_box_tail_complement h u, top,
    box_comm (partitionValue W _), ← add_assoc_indexElement hOrthOn hSwap2, names, ← indexElement_eq_box_union (pairIndexImage_disjoint (by simpa using ha))]
private theorem liftCandidate_superset_eq (hg : ∀ a, (survives g a).support ⊆ {a, i}) (hi : i ∈ t) (e : ∀ a ∉ t, survives g a = basisVector a)
    {t' : Finset ℕ} (ht : t ⊆ t') : liftCandidate D η l G g i t' = liftCandidate D η l G g i t := by
  rw [← Finset.union_eq_right.2 ht]
  clear ht
  induction t' using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert a r _ ih =>
    rw [Finset.union_insert]
    by_cases ha : a ∈ t ∪ r
    · rw [Finset.insert_eq_of_mem ha, ih]
    · rw [liftCandidate_insert_eq h hG hg (Finset.mem_union_left r hi) ha (e a fun ha' => ha (Finset.mem_union_left r ha')), ih]

private theorem exists_elementary_lift_data {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : ∃ (g : LinearGroup p j) (i : ℕ) (t : Finset ℕ), i ∈ t ∧
    (∀ a, a ∈ t ↔ φ (Finsupp.single a 1) ≠ 0) ∧ survives g i = basisVector i ∧ (∀ a, (survives g a).support ⊆ {a, i}) ∧
    ∀ d, (∀ a, d ≤ a → φ (Finsupp.single a 1) = 0) → kernelLiftWithCorrection D η l G 1 φ d = liftCandidate D η l G g i t := by
  obtain ⟨g, i, t, hi, ht, off, self, supp, ad⟩ := exists_sparse_kernel_basis (j := j) hφ
  refine ⟨g, i, t, hi, ht, self, supp, fun d hd => ?_⟩
  have sub : t ⊆ Finset.range d := fun a ha => Finset.mem_range.2 (lt_of_not_ge fun hda => (ht a).1 ha (hd a hda))
  have z : subspaceLiftSum G (LinearMap.ker φ ⊓ firstCoordsSubmodule p d) d = coneSum (Finset.range d) fun a => point2 G (a ≠ i) (evenLinearForm (survives g a)) :=
    (submodule_value_eq_generator_sum h hG (ad d sub)).trans (finsetBoxSum_congr fun a ha => if_congr (by simp [ha]) rfl rfl)
  obtain ⟨f₁, f₂⟩ := liftCandidate_parts_fixed h hG supp (sub hi)
  rw [← liftCandidate_superset_eq h hG supp hi off sub, kernelLiftWithCorrection, z, correctionSum, liftCandidate]
  exact add_assoc_indexElement (f₁.supported_on_of_depends_on (restrict_dependsOn _)) (f₂.supported_on_of_depends_on (restrict_dependsOn _))
end MixedLift
open MixedLift

variable [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G) {d : ℕ}
include h hG
variable {φ : CoordDual p} (hφ : IsAdmissibleForm p φ)
include hφ
theorem liftFunctional_eq_of_vanish (hd : ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0) : functionalElement D η l G φ = kernelLiftWithCorrection D η l G 1 φ d := by
  obtain ⟨g, i, t, -, -, -, -, e⟩ := exists_elementary_lift_data h hG hφ
  have ex : ∃ d, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 := ⟨d, hd⟩
  rw [functionalElement, dite_eq_left ex, e _ ex.choose_spec, e d hd]
theorem liftFunctional_polar_supported : InFixedPolar (functionalElement D η l G φ) ∧ ∀ s : Finset ℕ, (∀ i ∉ s, φ (Finsupp.single i 1) = 0) →
    SupportedOn (s.image fun i => digitIndex (p ^ (j + 1)) (evenEmbedding i)) (functionalElement D η l G φ) := by
  obtain ⟨d, hd⟩ := eventually_atTop.1 hφ.2
  rw [liftFunctional_eq_of_vanish h hG hφ hd]
  refine ⟨?_, fun s hs => ?_⟩
  · obtain ⟨of_equiv2, outputNode, on, eval_pairing_cancels, -⟩ := lift_opposite_polar_supported_cancels h hG (exists_pair_consistency_factorization d)
    simpa [kernelLiftWithCorrection] using (polar_box_smul_opposites of_equiv2 ⟨(submoduleValue_polar_fixed_gram_nonneg h hG le_rfl).1, _, supportedOn_oppositeBase h hG le_rfl⟩ ⟨outputNode, _, on⟩
      (submoduleValue_polar_fixed_gram_nonneg h hG inf_le_right).1 (eval_pairing_cancels (LinearMap.ker φ ⊓ firstCoordsSubmodule p d) d inf_le_right le_rfl) 1).2
  · obtain ⟨g, i, t, hi, ht, -, supp, e⟩ := exists_elementary_lift_data h hG hφ
    rw [e d hd]
    exact (liftCandidate_supportedOn h hG supp hi).mono (Finset.image_subset_image fun a ha => not_not.1 (mt (hs a) ((ht a).1 ha)))
theorem eventually_gram_liftFunctional_zero : ∀ᶠ d in atTop, pairing2 (hasOppositePairs G d) (functionalElement D η l G φ) = 0 := by
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  filter_upwards [eventually_ge_atTop d₀] with d hd
  obtain ⟨of_equiv2, -, -, eval_pairing_cancels, -⟩ := lift_opposite_polar_supported_cancels h hG (exists_pair_consistency_factorization d)
  have par : ∀ ExpansionTermIndex ≤ firstCoordsSubmodule p d, MetricCone.Orthogonal2 (correctionSum D η l 1 d) (fullLiftSum G d) (subspaceLiftSum G ExpansionTermIndex d) := fun ExpansionTermIndex hB =>
    MetricCone.Orthogonal2.symm ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 (eval_pairing_cancels ExpansionTermIndex d hB le_rfl))
  have bot := par ⊥ bot_le
  rw [liftFunctional_eq_of_vanish h hG hφ fun i hi => hd₀ i (hd.trans hi), kernelLiftWithCorrection, ← submoduleValue_bot h hG,
    MetricCone.Orthogonal2.inner_box_left_of_compatible ((box_comm _ _).trans of_equiv2) (par _ inf_le_right) bot, (submoduleValue_gram_and_sup_inf h hG bot_le inf_le_right).1]
  rw [MetricCone.Orthogonal2, fullLiftSum, (submoduleValue_gram_and_sup_inf h hG bot_le le_rfl).1] at bot
  rw [bot_inf_eq] at bot ⊢
  linarith
omit hφ in
theorem liftFunctional_lapply (i : ℕ) : functionalElement D η l G (Finsupp.lapply i) =
    G.up (j + 1) (evenLinearForm (basisVector i)) ⊞₂ (tailComplementSum D η l j (evenLinearForm (basisVector i)) ⊞₂ (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).neg2 W) := by
  have val : ∀ a, (Finsupp.lapply i : CoordDual p) (Finsupp.single a 1) ≠ 0 ↔ a = i := fun a => by
    simp [Finsupp.single_apply]
  have eventually_low_gap_top : ∀ a, i + 1 ≤ a → (Finsupp.lapply i : CoordDual p) (Finsupp.single a 1) = 0 := fun a ha =>
    not_not.1 (mt (val a).1 (by omega))
  have hφ : IsAdmissibleForm p (Finsupp.lapply i) :=
    ⟨fun e => (val i).2 rfl (by rw [e, LinearMap.zero_apply]), eventually_atTop.2 ⟨i + 1, eventually_low_gap_top⟩⟩
  obtain ⟨g, i', t, hi, ht, self, supp, e⟩ := exists_elementary_lift_data h hG hφ
  obtain rfl : i' = i := (val i').1 ((ht i').1 hi)
  obtain rfl : t = {i'} := Finset.ext fun a => by rw [ht, val, Finset.mem_singleton]
  obtain ⟨f₁, f₂⟩ := liftCandidate_parts_fixed h hG supp hi
  rw [liftFunctional_eq_of_vanish h hG hφ eventually_low_gap_top, e _ eventually_low_gap_top, liftCandidate, ← add_assoc_indexElement (f₁.supported_on_of_depends_on (restrict_dependsOn _)) (f₂.supported_on_of_depends_on (restrict_dependsOn _)),
    finsetBoxSum_singleton, finsetBoxSum_singleton, mixed_lift_of_false G (by simp), self, pairIndexImage, Finset.image_singleton, SignedDigitExpansion.neg2, coordinateExpansion, map_one,
    one_smul]
  rfl

end AuxiliaryTheory.PrimeCoordinates
