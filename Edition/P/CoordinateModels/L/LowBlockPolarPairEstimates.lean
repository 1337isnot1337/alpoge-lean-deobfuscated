/- Reading edition
Combines coordinate independence, logarithmic index identities and complementary polar
generators to bound the Gram pairing for submodules supported on initial coordinates.
-/

module
public import P.CoordinateModels.F.FiniteBlockProjectionAndGramIdentities
public import P.PrimeCoordinates.M.MixedLiftTailDecomposition
public import P.PrimeCoordinates.S.SupportIndependentStabilizerProjection
import P.PrimeCoordinates.S.SignedCoordinateSumsForShears

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LowBlockEstimates
open MetricCone PrimeCoordinates MixedLift
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : Condition p m}

theorem low_eq_diagonal (d : ℕ) : low p m d = diagonal2 (1 : LinearGroup p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_diagonal_iff fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem low_mono {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem low_disjoint_span_basis (d : ℕ) : Disjoint (low p m d) (.span _ {basisVector d}) :=
  (isCompl_low_tail d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem inf_low_succ_of_basis_mem (h : basisVector d ∈ C) : C ⊓ low p m (d + 1) = .span _ {basisVector d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {basisVector d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem sup_inf_low_of_tail_mem (h : ∀ l, d ≤ l → basisVector l ∈ C) (h' : ∀ l, d ≤ l → basisVector l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ eventually_low_gap_top 1 d := by
    rw [sup_sup_distrib_right, ← eq_low_sup_tail h, ← eq_low_sup_tail h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (isCompl_low_tail d).symm.inf_eq_bot, sup_bot_eq]

theorem log_index_eq_sub_of_fg (h : N.FG) (C : Condition p m) : logRelIndex N C = logRelIndex N ⊥ - logRelIndex (N ⊓ C) ⊥ := by
  rw [logIndex_tower bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), logIndex_inf, add_sub_cancel_right]

theorem log_index_top_eq_sub_of_tail_mem (h : ∀ l, d ≤ l → basisVector l ∈ C) : logRelIndex ⊤ C = logRelIndex (low p m d) ⊥ - logRelIndex (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((isCompl_low_tail d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (eq_low_sup_tail h).ge) _))
  rw [← top, logIndex_sup, log_index_eq_sub_of_fg (low_fg d), inf_comm]

theorem integral_self_add_complement (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) :
    logInner p γ γ + logInner p γ (lam • windowOne p - γ) = lam * logIntegral p γ := by
  rw [← logInner_add_right hγ.1 ((isWindowWeight_windowOne.smul lam).sub2 hγ.1.1).1 hγ.1, logInner, logIntegral, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ admissibleWindow p
  · simp [windowOne, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem nondegenerate_basis (l : ℕ) : Uniform2 (coordForm ι (basisVector l : LevelVector p m)) := nondegenerate_tripleForm_survives ι 1 l

theorem mutually_indep_basis_forms (s : Finset ℕ) : mutuallyIndep fun l : s => coordForm ι (basisVector l : LevelVector p m) :=
  (nondegenerate_family_iff.1 (ShearSymmetry.nondegenerate_coord_forms_finset ι (1 : LinearGroup p m) s)).2

theorem fixed_initial_of_fixed_basis {l : ℕ} (h : l < d) {y : W.M.F} (hy : Invariant2 (coordForm ι (basisVector l : LevelVector p m)) y) :
    Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) y :=
  hy.mono (pair_index_mutual_dependence (linear_form_dependsOn_initial ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem initial_coord_set_succ (q d : ℕ) : initialCoordSet q ι (d + 1) = initialCoordSet q ι d ∪ pairIndexImage q ι {d} := by
  rw [initialCoordSet, initialCoordSet, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem initial_disjoint_next_pair (q d : ℕ) : Disjoint (initialCoordSet q ι d) (pairIndexImage q ι {d}) := pairIndexImage_disjoint (by simp)

theorem indep_basis_initial (d : ℕ) : Indep (coordForm ι (basisVector d : LevelVector p m)) (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) :=
  indep_of_disjoint_supports (tripleForm_dependsOn_image ι (s := {d}) Finsupp.support_single_subset) (restrict_dependsOn _)
    (initial_disjoint_next_pair _ d).symm

theorem partition_basis_eq_pair (d : ℕ) : partitionValue W (coordForm ι (basisVector d : LevelVector p m)) = partitionValue W (restrictTo (pairIndexImage (p ^ (m + 1)) ι {d})) := by
  rw [partitionElement_image_eq_boxSum, MixedLift.finsetBoxSum_singleton, coordForm, linear_form_single_one, ← (singleton_copySupport_is_coord (twice_last_radius_le_twice_total p m) _).top, copySupport_top]

variable [W.IsDense]

theorem box_assoc_smul_index_element {I : Finset CoordSlot} {x y : W.M.F} (hx : SupportedOn I x) (hy : SupportedOn I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • indexElement W I) = x ⊞₂ y ⊞₂ c • indexElement W I :=
  (MetricCone.Orthogonal2.box_assoc2 (smul_box_eq_zero (neg_box_top I) c) ((orthogonal_index_partition hx).smul_left2 c) ((orthogonal_index_partition hy).smul_left2 c)).symm

theorem box_sum_polar_fixed_initial {x : ℕ → W.M.F} (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (coordForm ι (basisVector l : LevelVector p m)) (x l)) (d : ℕ) :
    InFixedPolar (coneSum (Finset.range d) x) ∧ Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (coneSum (Finset.range d) x) :=
  ⟨(finsetBoxSum_polarFixed_of_indep (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _) fun l _ => polarFixedPair_zero (hx l).1 (hx l).2).1,
    (stabilizer_fixed_closed_subcone _).1.coneSum fun l hl => fixed_initial_of_fixed_basis (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : Scheme2 D) (hγ : isWindowWeight p γ)
include hγ

theorem block_element_fixed_initial (h : N ≤ low p m d) : Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (S.finiteBlockFiltration γ ι N) :=
  (S.finiteBlockFiltration_properties hγ (fg_of_le (low_fg d) h)).2.1.mono (pair_index_mutual_dependence (dependsOn_initial h))

theorem block_element_supported_initial (h : N ≤ low p m d) : SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.finiteBlockFiltration γ ι N) :=
  (block_element_fixed_initial S hγ h).supported_on_of_depends_on (restrict_dependsOn _)

theorem generator_mem_cone {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : InFixedPolar (S.G γ n n E) ∧ Invariant2 E (S.G γ n n E) :=
  ⟨(S.up_symmetric hγ le_rfl).outputNode E hE, (S.up_symmetric hγ le_rfl).eqv.perm_apply_eq_of_fixes_torsion hE⟩

theorem coeff_mem_of_mem_real_span {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (lam : ℝ≥0) :
    InFixedPolar (S.co γ lam n E) ∧ Invariant2 E (S.co γ lam n E) :=
  ⟨(S.co_symmetric hγ lam n).outputNode E hE, (S.co_symmetric hγ lam n).eqv.perm_apply_eq_of_fixes_torsion hE⟩

theorem polar_fixed_pair_generator_complement (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    PolarFixedPair E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(generator_mem_cone S hγ hE).1, (coeff_mem_of_mem_real_span S hγ hE lam).1, S.generator_box_co_eq_smul_partition hγ le hE ▸ (polar_partitionElement hE.1).smul lam, (generator_mem_cone S hγ hE).2,
    (coeff_mem_of_mem_real_span S hγ hE lam).2⟩

theorem block_element_low_eq_box_sum (d : ℕ) : S.finiteBlockFiltration γ ι (low p m d) =
    coneSum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (coordForm ι (basisVector l : LevelVector p m)) := by
  have flat : HasCommonFlatCone (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (coordForm ι (basisVector l : LevelVector p m)) :=
    hasCommonFlatCone_of_indep (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _) fun l _ => generator_mem_cone S hγ (nondegenerate_basis l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, low_eq_diagonal, S.finiteBlockFiltration_diagonal hγ fun _ => le_rfl]
  rfl

theorem block_element_span_basis_sup (h : N ≤ low p m d) :
    S.finiteBlockFiltration γ ι (.span _ {basisVector d} ⊔ N) = S.G γ (m + 1) (m + 1) (coordForm ι (basisVector d : LevelVector p m)) ⊞₂ S.finiteBlockFiltration γ ι N := by
  rw [← S.finiteBlockFiltration_linePoint hγ (show IsPrimitive2 (basisVector d : LevelVector p m) from basis_isPrimitive 1 d) le_rfl, linePoint_full,
    S.box_finiteBlock_eq_sup_inf hγ (Submodule.fg_span_singleton _) (fg_of_le (low_fg d) h),
    ((low_disjoint_span_basis d).symm.mono_right h).eq_bot, S.finiteBlockFiltration_bot hγ, box_zero]

theorem low_box_complement_eq_partition (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.finiteBlockFiltration γ ι (low p m d) ⊞₂ coneSum (Finset.range d) (fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) =
      lam • partitionValue W (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) := by
  rw [block_element_low_eq_box_sum S hγ, initialCoordSet_partition_eq_boxSum ι (exists_pair_consistency_factorization d : finitaryLinearGroup.Support2 (1 : LinearGroup p m) d), smul_box_sum,
    (finsetBoxSum_polarFixed_of_indep (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _) fun l _ => polar_fixed_pair_generator_complement S hγ le (nondegenerate_basis l)).2.2]
  exact MixedLift.finsetBoxSum_congr fun l _ => S.generator_box_co_eq_smul_partition hγ le (nondegenerate_basis l)

theorem log_index_mul_pairing_le_gram (h : N ≤ low p m d) : logInner p γ (lam • windowOne p - γ) * logRelIndex N ⊥ ≤
    pairing2 (S.finiteBlockFiltration γ ι N) (coneSum (Finset.range d) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) := by
  have hγ' : isWindowWeight p (lam • windowOne p - γ) := (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1
  have hPolarFamily : ∀ l, InFixedPolar (lam • combined_hypotheses D (m + 1) (coordForm ι (basisVector l : LevelVector p m))) ∧
      Invariant2 (coordForm ι (basisVector l : LevelVector p m)) (lam • combined_hypotheses D (m + 1) (coordForm ι (basisVector l : LevelVector p m))) := fun l =>
    ⟨((Scheme2.complement_digit_sum_symmetric2 (D := D) _).outputNode _ (nondegenerate_basis l)).smul lam,
      (stabilizer_fixed_closed_subcone _).1.smul lam _ ((Scheme2.complement_digit_sum_symmetric2 (D := D) _).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis l))⟩
  have hExpansion7 : ∀ E, S.G (lam • windowOne p - γ) (m + 1) (m + 1) E ⊞₂ lam • combined_hypotheses D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.generator_full_eq_scheme]; rfl
  have split := (finsetBoxSum_polarFixed_of_indep (s := Finset.range d) (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _) fun l _ =>
    ⟨(generator_mem_cone S hγ' (nondegenerate_basis l)).1, (hPolarFamily l).1, hExpansion7 _ ▸ (coeff_mem_of_mem_real_span S hγ (nondegenerate_basis l) lam).1,
      (generator_mem_cone S hγ' (nondegenerate_basis l)).2, (hPolarFamily l).2⟩).2.2
  simp only [hExpansion7] at split
  rw [← split, ← block_element_low_eq_box_sum S hγ', ← S.gram_finiteBlockFiltration_low hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.gram_nonneg_of_finite_coord_fixed hγ (fg_of_le (low_fg d) h) ⟨_, (box_sum_polar_fixed_initial hPolarFamily d).2⟩)).trans (inner_box_left_of_compatible _ _ _)

end AuxiliaryTheory.CoordinateModels.LowBlockEstimates
