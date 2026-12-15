/- Reading edition
Puts even-indexed digit coordinates mod p^(j+1) into general position, proves pairs on
disjoint index sets are disjoint, and constructs on dense ambients a pair of opposite
filtration elements satisfying the pairing box conditions.
-/

module

public import P.PrimeCoordinates.D.DigitExpansionsOfPolarFamiliesPart2
public import P.PrimeCoordinates.G.GrowthMatchingClosureLemmasPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem nondegenerate_unit_matrix_transform {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : SampleDomain → R} (h : Uniform2 (pair2 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) R} (hg : IsUnit g) :
    Uniform2 (pair2 (ratio_scalar_descends (g 0) ![E₁, E₂]) (ratio_scalar_descends (g 1) ![E₁, E₂])) := by
  convert nondegenerate_comp_bijective h (f := fun x => (g.mulVec ![x.1, x.2] 0, g.mulVec ![x.1, x.2] 1))
    (Finite.injective_iff_bijective.1 fun x y e => by
      have := Matrix.mulVec_injective_of_isUnit hg (funext fun i => by
        fin_cases i; exacts [congrArg Prod.fst e, congrArg Prod.snd e])
      exact Prod.ext (congrFun this 0) (congrFun this 1)) using 1
  funext ω
  simp [ratio_scalar_descends, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
private theorem slotCompression_zero_one2 : slotCompression p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  haveI : Fact (1 < p ^ (j + 1)) := ⟨two_le_prime_pow_succ p j⟩
  simp [slotCompression, ZMod.val_one]
section GaussianRayAgreement
variable [W.IsDense] (D : WeightedSupportSystem W) {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
theorem controlled_approx_prefix_sum_of_unit (hp : 3 ≤ p) (h : Uniform2 (pair2 E₁ E₂))
    {g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))}
    (hg : IsUnit g) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) :
    ControlledApprox (prefixPartitionSum W (j + 1) E₁ ⊞₂ prefixPartitionSum W (j + 1) E₂)
      (weighted_digit_sum_mem D (j + 1) γ (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ weighted_digit_sum_mem D (j + 1) γ' (ratio_scalar_descends (g 1) ![E₁, E₂]))
      (weighted_digit_sum_mem D (j + 1) γ (bracket2 (slotCompression p 0 (g 0 0)) (slotCompression p 0 (g 0 1)) E₁ E₂) ⊞₂
        weighted_digit_sum_mem D (j + 1) γ' (bracket2 (slotCompression p 0 (g 1 0)) (slotCompression p 0 (g 1 1)) E₁ E₂)) := by
  obtain ⟨u₀, u₁, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_unit_matrix_transform h hg)
  have := chart2 (D := D) (nondegenerate_fin_two h) g hg ![γ, γ'] (fun α => by fin_cases α <;> assumption)
    (fun α => weighted_digit_sum_mem D (j + 1) (![γ, γ'] α) (ratio_scalar_descends (g α) ![E₁, E₂]))
    (fun α => by fin_cases α; exacts [(weighted_digit_sum_symmetric hγ).eqv.perm_apply_eq_of_fixes_torsion u₀, (weighted_digit_sum_symmetric hγ').eqv.perm_apply_eq_of_fixes_torsion u₁])
    (fun α => controlled_refl _ _) hp
  simp [familyPrefixPartitionSum, finsetBoxSum_split_pair] at this
  convert this using 2 <;>
  · unfold weighted_digit_sum_mem
    refine finsetBoxSum_congr fun i hi => ?_
    rw [slot_digitLinearCombo _ _ _ _ (Finset.mem_range.1 hi)]
    congr 1
    funext ω
    simp [digitLinearCombination, ratio_scalar_descends, Fin.sum_univ_two]
theorem controlled_sum_partition (hp : 3 ≤ p) (h : Uniform2 (pair2 E₁ E₂)) : ControlledApprox (prefixPartitionSum W (j + 1) E₁ ⊞₂ prefixPartitionSum W (j + 1) E₂)
    (partitionValue W fun ω => E₁ ω + E₂ ω) (partitionValue W (bracket2 1 1 E₁ E₂)) := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  have d₀ : slotCompression p 0 (0 : ZMod (p ^ (j + 1))) = 0 := by simp [slotCompression]
  have hg : IsUnit (!![1, 1; 1, 0] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) := by
    simp [Matrix.isUnit_iff_isUnit_det]
  obtain ⟨u₀, u₁, -⟩ := nondegenerate_pair_iff.1 (nondegenerate_unit_matrix_transform h hg)
  have v₀ := (nondegenerate_pair_iff.1 (nondegenerate_combo_pair one_ne_zero 1 h)).1
  have v₁ := (nondegenerate_pair_iff.1 (nondegenerate_combo_pair one_ne_zero 0 h)).1
  have := controlled_approx_prefix_sum_of_unit D hp h hg (γ := fun _ => 1) (γ' := 0) (fun _ => isAdmissibleWeight.const 1)
    (fun _ => isAdmissibleWeight.const 0)
  simp [slotCompression_zero_one2, d₀] at this u₀ u₁
  rw [weighted_digit_sum_zero D u₁, weighted_digit_sum_zero D v₁, box_zero, box_zero, weighted_digit_sum_one u₀, weighted_digit_sum_one v₀] at this
  convert this using 2
  funext ω
  simp [ratio_scalar_descends, Fin.sum_univ_two]
end GaussianRayAgreement

abbrev evenPairIndex (p j l : ℕ) : CoordSlot := digitIndex (p ^ (j + 1)) (evenEmbedding l)
abbrev inputCoord (p j l : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := evenLinearForm (basisVector l : LevelVector p j)
def pairIndexSet (p j a b : ℕ) : Finset CoordSlot := {evenPairIndex p j a} ∪ {evenPairIndex p j b}

omit [Fact p.Prime] in
theorem evenPairIndex_inj {a b : ℕ} : evenPairIndex p j a = evenPairIndex p j b ↔ a = b :=
  ⟨fun e => evenEmbedding.injective (congrArg Prod.snd e :), fun e => e ▸ rfl⟩
omit [Fact p.Prime] in
theorem inputCoord_eq_coord (l : ℕ) : inputCoord p j l = coord2 _ (evenEmbedding l) := linear_form_single_one evenEmbedding l
theorem reduce_coeffs_basis (l : ℕ) : reduceCoeffs (basisVector l : LevelVector p j) = Finsupp.single l 1 := by
  rw [reduceCoeffs, Finsupp.mapRange_single, slotCompression_zero_one2]
theorem reduceCoeffs_basis_ne_zero (l : ℕ) : reduceCoeffs (basisVector l : LevelVector p j) ≠ 0 := by
  rw [reduce_coeffs_basis]
  exact Finsupp.single_ne_zero.2 one_ne_zero
theorem generalPosition_inputCoord (l : ℕ) : GeneralPosition2 {evenPairIndex p j l} (inputCoord p j l) := by
  refine ⟨nondegenerate_of_nonzero_reduction (reduceCoeffs_basis_ne_zero l), ?_⟩
  rw [inputCoord_eq_coord]
  exact singleton_copySupport_is_coord (two_le_prime_pow_succ p j) _
theorem generalPosition_pair {a b : ℕ} (h : a ≠ b) : GeneralPosition2 (pairIndexSet p j a b) (pair2 (inputCoord p j a) (inputCoord p j b)) :=
  (generalPosition_inputCoord a).pair2 (generalPosition_inputCoord b) (Finset.disjoint_singleton.2 fun e => h (evenPairIndex_inj.1 e))
omit [Fact p.Prime] in
theorem disjoint_pairIndexSet {a b c d : ℕ} (h : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    Disjoint (pairIndexSet p j a b) (pairIndexSet p j c d) := by
  simp [pairIndexSet, evenPairIndex_inj]
  tauto
structure PairingBoxLowerBound (W : ResidueClosureModel p) (j d : ℕ) (Ξ targetElement : W.M.F) : Prop where
  of_equiv2 : Filtration2.IsOpposite Ξ targetElement
  inv : ∀ x : W.M.F, GloballyFixed x → Filtration2.CancelsOnSteps Ξ targetElement x ∧ pairing2 Ξ x = 0
  two : ∀ a < d, ∀ b < d, a ≠ b → ∀ x y : W.M.F, SupportedOn (pairIndexSet p j a b) x →
    SupportedOn (pairIndexSet p j a b) y →
    asymptoticDist Ξ x y = asymptoticDist (prefixPartitionSum W (j + 1) (inputCoord p j a) ⊞₂ prefixPartitionSum W (j + 1) (inputCoord p j b)) x y
  slotCompression : ∀ (D : WeightedSupportSystem W) (γ : ℕ → ℝ → ℝ≥0), (∀ i, isAdmissibleWeight p (γ i)) → ∀ L, Uniform2 L →
    (∀ i < j + 1, determinedBy (slotCompression p i ∘ L) fun ω (α : Fin d) => slotCompression p i (inputCoord p j α ω)) →
    Filtration2.CancelsOnSteps Ξ targetElement (weighted_digit_sum_mem D (j + 1) γ L)
  neg : ∀ I ⊆ initialCoordSet (p ^ (j + 1)) evenEmbedding d, Filtration2.CancelsOnSteps Ξ targetElement (indexElement W I)

variable [W.IsDense]
theorem inFixedPolar_and_fixed_prefix {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    InFixedPolar (prefixPartitionSum W n E) ∧ Invariant2 E (prefixPartitionSum W n E) := by
  obtain ⟨E', -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  exact (digit_sums_opposite_and_cancel (D := exists_pow_two_decay_bound.some) hE hB).2.1
theorem exists_pairing_box_lower_bound (W : ResidueClosureModel p) [W.IsDense] (j d : ℕ) : ∃ Ξ targetElement, PairingBoxLowerBound W j d Ξ targetElement := by
  classical
  have hq := two_le_prime_pow_succ p j
  haveI : NeZero (p ^ (j + 1)) := ⟨by omega⟩
  have hE : Uniform2 fun ω (α : Fin d) => inputCoord p j α ω := by
    simpa [inputCoord_eq_coord] using nondegenerate_coord_family hq (Fin.valEmbedding.trans evenEmbedding)
  obtain ⟨targetElement, of_equiv2, ⟨hFamilyValid, hValidAux⟩, ⟨hFamilyPrime, hPrimeAux⟩, -, hFamilyAux⟩ :=
    exists_digitSum_opposite (W := W) hE (by simpa [inputCoord_eq_coord] using initial_coords_is_copySupport evenEmbedding hq d)
  have hPointwiseFamily := fun (y : W.M.F) => cancellation_and_gram_of_invariant (p := y) of_equiv2 ⟨hFamilyValid, hValidAux.finitely_supported⟩ ⟨hFamilyPrime, hPrimeAux.finitely_supported⟩
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  have hRestrictValid : ∀ I, GeneralPosition2 I (restrictTo I) := fun I => ⟨coordinate_restriction_nondegenerate I, Locality.copySupport_is_iff_ker_eq_agreeOn.2 (ker_restrict I)⟩
  have hRestrictedLevel : ∀ I ⊆ initialCoordSet (p ^ (j + 1)) evenEmbedding d,
      Filtration2.CancelsOnSteps (familyPrefixPartitionSum W (j + 1) fun α : Fin d => inputCoord p j α) targetElement (partitionValue W (restrictTo I)) := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact fun _ => (hPointwiseFamily _ fun g => partitionElement_fixedByStabilizer
        (Locality.loc_restrict ∅) g (funext fun _ => funext fun ⟨_, h⟩ => absurd h (by simp))).1
    | insert n I hn ih =>
      intro hI
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 (hI (Finset.mem_insert_self _ _))
      have hIndexAtLevel := generalPosition_inputCoord (p := p) (j := j) l
      have hd := Finset.disjoint_singleton_left.2 hn
      rw [Finset.insert_eq, show partitionValue W (restrictTo ({evenPairIndex p j l} ∪ I)) = _ from
        (hIndexAtLevel.pair2 (hRestrictValid I) hd).is.top.trans (partitionElement_pair_of_indep (hIndexAtLevel.linear_independent_of_cover (hRestrictValid I) hd)).1]
      exact (flat_cancels_on_steps of_equiv2).box _ (weighted_digit_sum_one (D := D) hIndexAtLevel.exists_uniform_multiplier_of_lifts ▸ (flat_cancels_on_steps of_equiv2).coneSum
        fun i hi => by
          rw [Finset.mem_range] at hi
          exact hFamilyAux i hi _ (((D.eqv _ (isAdmissibleWeight.const 1)).perm_apply_eq_of_fixes_torsion (hIndexAtLevel.exists_uniform_multiplier_of_lifts.comp (balanced_digit hi))).mono
            fun _ _ e => congrFun e ⟨l, Finset.mem_range.1 hl⟩)) _
        (ih fun m hm => hI (Finset.mem_insert_of_mem hm))
  have hSingletonCoord : ∀ α : ℕ, SupportedOn {evenPairIndex p j α} (prefixPartitionSum W (j + 1) (inputCoord p j α)) := fun α =>
    (generalPosition_inputCoord α).supported_on_of_depends_on (inFixedPolar_and_fixed_prefix (generalPosition_inputCoord α).exists_uniform_multiplier_of_lifts).2
  refine ⟨_, targetElement, of_equiv2, fun x hx => (hPointwiseFamily x hx).imp_right And.left,
    fun a ha b hb hab x y hx hy => ?_, fun D γ hγ L hL hLift => (flat_cancels_on_steps of_equiv2).coneSum
      fun i hi => by
        rw [Finset.mem_range] at hi
        exact hFamilyAux i hi _ (((D.eqv _ (hγ i)).perm_apply_eq_of_fixes_torsion (hL.comp (balanced_digit hi))).mono (hLift i hi)),
    fun I hI => ?_⟩
  · obtain ⟨𝒦, flat, mem, hFamilyProperty⟩ := exists_flatSubcone_of_indep (nondegenerate_family_iff.1 hE).2
      (x := fun α : Fin d => prefixPartitionSum W (j + 1) (inputCoord p j α)) fun α => inFixedPolar_and_fixed_prefix ((nondegenerate_family_iff.1 hE).1 α)
    have cone : IsBoxCone 𝒦 := ⟨flat.zero, flat.smul, flat.box⟩
    have := FlatSubcone.box_box_comm flat (mem ⟨a, ha⟩) flat.zero (mem ⟨b, hb⟩)
      (cone.coneSum (s := (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩) fun α _ => mem α)
    rw [box_zero, zero_box] at this
    rw [familyPrefixPartitionSum, ← Finset.insert_erase (Finset.mem_univ (⟨a, ha⟩ : Fin d)), ← Finset.insert_erase
      (Finset.mem_erase.2 ⟨fun e => hab (congrArg Fin.val e).symm,
        Finset.mem_univ (⟨b, hb⟩ : Fin d)⟩),
      finset_box_sum_insert_of_flat flat (by simp [Fin.ext_iff, hab]) fun i _ => mem i,
      finset_box_sum_insert_of_flat flat (by simp) fun i _ => mem i]
    refine (congrArg (asymptoticDist · x y) this).trans (asymptoticDist_box_disjoint
      (J := ((Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩).image fun α : Fin d => evenPairIndex p j (α : ℕ)) ?_
      (hFamilyProperty _ (cone.coneSum fun α _ => mem α)) ((supported_on_closed_subcone _).1.coneSum fun α hα =>
        (hSingletonCoord α).mono (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hα)))
      ((supported_on_closed_subcone _).1.box _ ((hSingletonCoord a).mono Finset.subset_union_left) _
        ((hSingletonCoord b).mono Finset.subset_union_right)) hx hy)
    simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_erase, pairIndexSet, Finset.mem_union,
      Finset.mem_singleton]
    rintro _ ⟨α, ⟨h₁, h₂, -⟩, rfl⟩ (e | e)
    exacts [h₂ (Fin.ext (evenPairIndex_inj.1 e)), h₁ (Fin.ext (evenPairIndex_inj.1 e))]
  ·
    rw [(hRestrictValid (initialCoordSet (p ^ (j + 1)) evenEmbedding d \ I)).indexElement_eq_box_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hI]
    refine (flat_cancels_on_steps of_equiv2).box _ (hRestrictedLevel _ Finset.sdiff_subset) _ ?_
    have top := (of_equiv2.compatible_iff_inner_add_eq_zero _).1 (hRestrictedLevel _ subset_rfl)
    have p₁ := orthogonal_of_opposite_cancels_on_steps (SignedDigitExpansion.of_equiv2 _) (SignedDigitExpansion.cancelsOnSteps_of_on (W := W) hValidAux)
    have p₂ := orthogonal_of_opposite_cancels_on_steps (SignedDigitExpansion.of_equiv2 _) (SignedDigitExpansion.cancelsOnSteps_of_on (W := W) hPrimeAux)
    simp only [MetricCone.Orthogonal2, copySupport_neg,
      show ∀ I, (SignedDigitExpansion.copySupport I).top W = partitionValue W (restrictTo I) from fun _ => rfl] at p₁ p₂
    rw [Set.mem_setOf_eq, of_equiv2.compatible_iff_inner_add_eq_zero, inner_comm (indexElement W _), inner_comm (indexElement W _)]
    rw [inner_comm (partitionValue W _), inner_comm (partitionValue W _)] at top
    linarith
end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
