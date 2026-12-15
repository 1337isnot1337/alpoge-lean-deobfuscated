/- Reading edition
Establishes monotonicity, intersection, and relative logarithmic index identities for
initial coordinate blocks, then combines cone polar-pair and box-sum decompositions to
lower-bound the pairing of a finite block filtration with complementary forms.
-/

module
public import P.CoordinateModels.F.FiniteBlockFiltrationLatticePart2
public import P.PrimeCoordinates.M.MixedLiftCorrectionSumsPart2
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality
import P.PrimeCoordinates.S.SignedCoordinateSumPolarConePart2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.LowBlockEstimates
open MetricCone PrimeCoordinates MixedLift
variable {p m : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : Condition p m}

theorem low_eq_diagonal (d : ℕ) : low p m d = diagonal2 (1 : LinearGroup p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, diagonal2]
  simp only [linePoint_full, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem low_mono {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem low_disjoint_span_basis (d : ℕ) : Disjoint (low p m d) (.span _ {basisVector d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [basisVector] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem low_succ_eq_span_sup (d : ℕ) : low p m (d + 1) = .span _ {basisVector d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem inf_low_succ_of_basis_mem (h : basisVector d ∈ C) : C ⊓ low p m (d + 1) = .span _ {basisVector d} ⊔ C ⊓ low p m d := by
  rw [low_succ_eq_span_sup, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem sup_inf_low_of_tail_mem (h : ∀ l, d ≤ l → basisVector l ∈ C) (h' : ∀ l, d ≤ l → basisVector l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ eventually_low_gap_top 1 d := by
    conv_lhs => rw [eq_low_sup_tail h, eq_low_sup_tail h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (isCompl_low_tail d).symm.inf_eq_bot, sup_bot_eq]

theorem log_index_eq_sub_of_fg (h : N.FG) (C : Condition p m) : logRelIndex N C = logRelIndex N ⊥ - logRelIndex (N ⊓ C) ⊥ := by
  have e := logIndex_tower (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [logIndex_inf] at e
  linarith

theorem log_index_top_eq_sub_of_tail_mem (h : ∀ l, d ≤ l → basisVector l ∈ C) :
    logRelIndex ⊤ C = logRelIndex (low p m d) ⊥ - logRelIndex (C ⊓ low p m d) ⊥ := by
  have le : eventually_low_gap_top 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : Condition p m) = low p m d ⊔ C :=
    le_antisymm ((isCompl_low_tail d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, logIndex_sup, log_index_eq_sub_of_fg (low_fg d), inf_comm (low p m d)]

theorem integral_self_add_complement (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) :
    logInner p γ γ + logInner p γ (lam • windowOne p - γ) = lam * logIntegral p γ := by
  rw [← logInner_add_right hγ.1 ((isWindowWeight_windowOne.smul lam).sub2 hγ.1.1).1 hγ.1, logInner, logIntegral,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ admissibleWindow p
  · simp [windowOne, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem nondegenerate_basis (l : ℕ) : Uniform2 (coordForm ι (basisVector l : LevelVector p m)) := by
  exact ShearSymmetry.nondegenerate_coord_form ι 1 l

theorem mutually_indep_basis_forms (s : Finset ℕ) : mutuallyIndep fun l : s => coordForm ι (basisVector l : LevelVector p m) := by
  exact (nondegenerate_family_iff.1 (ShearSymmetry.nondegenerate_coord_forms_finset ι 1 s)).2

theorem fixed_initial_of_fixed_basis {l : ℕ} (h : l < d) {y : W.M.F} (hy : Invariant2 (coordForm ι (basisVector l : LevelVector p m)) y) :
    Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (SupportedStabilizerProjections.determinedBy_restrict_of_dependsOn (linear_form_dependsOn_initial ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem initial_coord_set_succ (q d : ℕ) : initialCoordSet q ι (d + 1) = initialCoordSet q ι d ∪ pairIndexImage q ι {d} := by
  rw [initialCoordSet, initialCoordSet, pairIndexImage, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem initial_disjoint_next_pair (q d : ℕ) : Disjoint (initialCoordSet q ι d) (pairIndexImage q ι {d}) := by
  exact pairIndexImage_disjoint (Finset.disjoint_singleton_right.2 (by simp))

theorem indep_basis_initial (d : ℕ) : Indep (coordForm ι (basisVector d : LevelVector p m)) (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) := by
  exact indep_of_disjoint_supports (tripleForm_dependsOn_image ι Finsupp.support_single_subset) (restrict_dependsOn _)
    (initial_disjoint_next_pair _ d).symm

theorem partition_basis_eq_pair (d : ℕ) : partitionValue W (coordForm ι (basisVector d : LevelVector p m)) = partitionValue W (restrictTo (pairIndexImage (p ^ (m + 1)) ι {d})) := by
  rw [show coordForm ι (basisVector d : LevelVector p m) = coord2 _ (ι d) from linear_form_single_one ι d,
    ← (singleton_copySupport_is_coord (twice_last_radius_le_twice_total p m) (ι d)).top, copySupport_top, pairIndexImage, Finset.image_singleton]

variable [W.IsDense]

theorem box_assoc_smul_index_element {I : Finset CoordSlot} {x y : W.M.F} (hx : SupportedOn I x) (hy : SupportedOn I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • indexElement W I) = x ⊞₂ y ⊞₂ c • indexElement W I := by
  exact (MetricCone.Orthogonal2.box_assoc2 (smul_box_eq_zero (neg_box_top I) c) ((orthogonal_index_partition hx).smul_left2 c)
    ((orthogonal_index_partition hy).smul_left2 c)).symm

theorem box_sum_polar_fixed_initial {x : ℕ → W.M.F} (hx : ∀ l, InFixedPolar (x l) ∧ Invariant2 (coordForm ι (basisVector l : LevelVector p m)) (x l))
    (d : ℕ) :
    InFixedPolar (coneSum (Finset.range d) x) ∧ Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (coneSum (Finset.range d) x) := by
  exact ⟨(finsetBoxSum_polarFixed_of_indep (Z := fun l => coordForm ι (basisVector l : LevelVector p m)) (mutually_indep_basis_forms _)
    fun l _ => polarFixedPair_zero (hx l).1 (hx l).2).1,
    (stabilizer_fixed_closed_subcone _).1.coneSum fun l hl => fixed_initial_of_fixed_basis (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : Scheme2 D) (hγ : isWindowWeight p γ)
include hγ

theorem block_element_fixed_initial (h : N ≤ low p m d) : Invariant2 (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) (S.finiteBlockFiltration γ ι N) := by
  refine (S.finiteBlockFiltration_properties hγ (fg_of_le (low_fg d) h)).2.1.mono (SupportedStabilizerProjections.determinedBy_restrict_of_dependsOn
    fun _ _ agree => funext fun a => linear_form_dependsOn_initial ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem block_element_supported_initial (h : N ≤ low p m d) : SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) (S.finiteBlockFiltration γ ι N) := by
  exact (block_element_fixed_initial S hγ h).supported_on_of_depends_on (restrict_dependsOn _)

private theorem cone_co2 {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.coneGenerators n E) (S.co γ lam n E) := by
  rw [Scheme2.co, ← S.generator_full_eq_scheme]
  exact (Cone.gen (.inl ⟨_, n, (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem polar_fixed_pair_of_cone {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) {x y : W.M.F}
    (hx : Cone (S.coneGenerators n E) x) (hy : Cone (S.coneGenerators n E) y) : PolarFixedPair E x y :=
  have f := (S.generator_cone_flat_polar_fixed hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem cone_generators_stepLevel {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    InFixedPolar (S.G γ n n E) ∧ Invariant2 E (S.G γ n n E) := by
  exact (S.generator_cone_flat_polar_fixed hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem co_mem {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) (lam : ℝ≥0) :
    InFixedPolar (S.co γ lam n E) ∧ Invariant2 E (S.co γ lam n E) := by
  exact (S.generator_cone_flat_polar_fixed hE).2 _ (cone_co2 S hγ lam)

theorem polar_fixed_pair_generator_complement (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    PolarFixedPair E (S.G γ n n E) (S.co γ lam n E) := by
  exact polar_fixed_pair_of_cone S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (cone_co2 S hγ lam)

theorem block_element_low_eq_box_sum (d : ℕ) : S.finiteBlockFiltration γ ι (low p m d) =
    coneSum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (coordForm ι (basisVector l : LevelVector p m)) := by
  have flat : HasCommonFlatCone (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (coordForm ι (basisVector l : LevelVector p m)) :=
    hasCommonFlatCone_of_indep (mutually_indep_basis_forms _) fun l _ => cone_generators_stepLevel S hγ (nondegenerate_basis l)
  rw [low_eq_diagonal, S.finiteBlockFiltration_diagonal hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem block_element_span_basis_sup (h : N ≤ low p m d) :
    S.finiteBlockFiltration γ ι (.span _ {basisVector d} ⊔ N) = S.G γ (m + 1) (m + 1) (coordForm ι (basisVector d : LevelVector p m)) ⊞₂ S.finiteBlockFiltration γ ι N := by
  have mod := S.box_finiteBlock_eq_sup_inf (ι := ι) hγ (Submodule.fg_span_singleton (basisVector d : LevelVector p m))
    (fg_of_le (low_fg d) h)
  rw [((low_disjoint_span_basis d).symm.mono_right h).eq_bot, S.finiteBlockFiltration_bot hγ, box_zero, ← linePoint_full,
    S.finiteBlockFiltration_linePoint hγ (a := (basisVector d : LevelVector p m)) (basis_isPrimitive 1 d) le_rfl, linePoint_full] at mod
  exact mod.symm

theorem low_box_complement_eq_partition (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.finiteBlockFiltration γ ι (low p m d) ⊞₂
        coneSum (Finset.range d) (fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) =
      lam • partitionValue W (restrictTo (initialCoordSet (p ^ (m + 1)) ι d)) := by
  rw [block_element_low_eq_box_sum S hγ, (finsetBoxSum_polarFixed_of_indep (mutually_indep_basis_forms _) fun l _ => polar_fixed_pair_generator_complement S hγ le (nondegenerate_basis l)).2.2,
    initialCoordSet_partition_eq_boxSum ι (one_supported_in_range d), smul_box_sum]
  exact MixedLift.finsetBoxSum_congr fun l _ => S.generator_box_co_eq_smul_partition hγ le (nondegenerate_basis l)

theorem log_index_mul_pairing_le_gram (h : N ≤ low p m d) : logInner p γ (lam • windowOne p - γ) * logRelIndex N ⊥ ≤
    pairing2 (S.finiteBlockFiltration γ ι N) (coneSum (Finset.range d) fun l => S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m))) := by
  have co : isWindowWeight p (lam • windowOne p - γ) := (isWindowWeight_windowOne.smul lam).sub2 hγ.1.1
  have hNondegRange := fun l (_ : l ∈ Finset.range d) => polar_fixed_pair_of_cone S (nondegenerate_basis (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [Scheme2.co, ← S.generator_full_eq_scheme]
  rw [← (finsetBoxSum_polarFixed_of_indep (mutually_indep_basis_forms _) hNondegRange).2.2, ← block_element_low_eq_box_sum S co]
  refine le_trans ?_ (inner_box_left_of_compatible _ _ _)
  rw [S.gram_finiteBlockFiltration_low hγ co h]
  linarith [S.gram_nonneg_of_finite_coord_fixed (ι := ι) hγ (fg_of_le (low_fg d) h)
    ⟨_, (stabilizer_fixed_closed_subcone _).1.coneSum fun l hl => fixed_initial_of_fixed_basis (Finset.mem_range.1 hl) (hNondegRange l hl).fix'⟩]

end AuxiliaryTheory.CoordinateModels.LowBlockEstimates
