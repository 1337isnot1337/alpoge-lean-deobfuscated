/- Reading edition
Splits prime power residues into lower and upper digits, constructs supported opposites
for basis generators, and proves support bounds excluding a designated coordinate.
-/

module
public import P.CoordinateModels.C.CofiniteExtensionOfGradingRep
public import P.CoordinateModels.E.EventualFlatGaussianSplitCones
public import P.PrimeCoordinates.D.DigitPartitionConesAndOppositeFiltrations
public import P.PrimeCoordinates.E.EvenOddCoordinateShears
public import P.PrimeCoordinates.S.SupportIndependentStabilizerProjection

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

def model_integral_le_pow (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_low_high_digits {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (reduce2 p j x, model_integral_le_pow p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (model_integral_le_pow p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [reduce2, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : Condition p m}

abbrev shiftedName (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : CoordSlot := digitIndex (p ^ (m + 1)) (ι l)

def outsideOutputs (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset CoordSlot := (initialCoordSet (p ^ (m + 1)) ι d).erase (shiftedName p m ι l)

omit [Fact p.Prime] in
theorem disjoint_singleton_outsideOutputs : Disjoint {shiftedName p m ι l} (outsideOutputs p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem mem_outsideOutputs_of_ne {k : ℕ} (hk : k < d) (ne : k ≠ l) : shiftedName p m ι k ∈ outsideOutputs p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (ShearSymmetry.digitIndex_injective_iff.1 e)), ShearSymmetry.mem_initialCoordSet_iff.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem outsideOutputs_union_singleton (hl : l < d) : outsideOutputs p m ι l d ∪ {shiftedName p m ι l} = initialCoordSet (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (ShearSymmetry.mem_initialCoordSet_iff.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem basis_form_dependsOn_of_mem {I : Finset CoordSlot} (h : shiftedName p m ι l ∈ I) : DependsOn (coordForm ι (basisVector l : LevelVector p m)) (I : Set CoordSlot) := by
  rw [coordForm, basisVector, linear_form_single_one]
  exact ShearSymmetry.coord_dependsOn_of_mem h

omit [Fact p.Prime] in
theorem apply_eq_zero_of_mem_hyp {a : LevelVector p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem block_forms_depend_on_outsideOutputs (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (restrictedCoords ι N) (outsideOutputs p m ι l d : Set CoordSlot) := fun ω ω' e => funext fun a => by
  simp only [restrictedCoords, coordForm, tripleForm]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (ShearSymmetry.coord_dependsOn_of_mem (mem_outsideOutputs_of_ne ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (apply_eq_zero_of_mem_hyp (h' a.2))

theorem copySupport_singleton_is_basis_form : (SignedDigitExpansion.copySupport {shiftedName p m ι l}).Is (coordForm ι (basisVector l : LevelVector p m)) := by
  rw [coordForm, basisVector, linear_form_single_one]
  exact singleton_copySupport_is_coord (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem basisVector_is_basis_image : IsPrimitive2 (basisVector l : LevelVector p m) := basis_isPrimitive 1 l

theorem nondegenerate_basis : Uniform2 (coordForm ι (basisVector l : LevelVector p m)) := nondegenerate_of_primitive basisVector_is_basis_image

variable {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : withinBounds p γ lam)
namespace Scheme2
include ok

theorem exists_fixed_partition_complement {n j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) : ∃ y, InFixedPolar y ∧ Invariant2 E y ∧
    S.G γ n j E ⊞₂ y = lam • partitionValue W E ∧
    ∀ j' ≤ j, lam * pairing2 (S.G γ n j' E) (partitionValue W E) ≤ pairing2 (S.G γ n j' E) (S.G γ n j E) + pairing2 (S.G γ n j' E) y := by
  have bij := bijective_low_high_digits (p := p) hj
  have two : Uniform2 (pair2 (reduce2 p j ∘ E) (model_integral_le_pow p n j ∘ E)) := Locality.nondegenerate_comp_equiv hE (.ofBijective _ bij)
  obtain ⟨u₁, secondVolume, ind⟩ := nondegenerate_pair_iff.1 two
  have co := S.co_symmetric ok.pf lam j
  have hSplit : InFixedPolar (lam • partitionValue W (model_integral_le_pow p n j ∘ E)) := (polar_partitionElement secondVolume.1).smul lam
  have fF2 : Invariant2 (model_integral_le_pow p n j ∘ E) (lam • partitionValue W (model_integral_le_pow p n j ∘ E)) := (stabilizer_fixed_closed_subcone _).1.smul lam _ (partitionElement_fixedByStabilizer secondVolume.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (reduce2 p j ∘ E) := fun j' h => by rw [← S.generator_up h hj]
  have symmetric2 := fun j' (h : j' ≤ j) => S.up_symmetric ok.pf h
  refine ⟨S.co γ lam j (reduce2 p j ∘ E) ⊞₂ lam • partitionValue W (model_integral_le_pow p n j ∘ E),
    (invariantPart_and_polar_box_of_indep ind (co.outputNode _ u₁) (co.eqv.perm_apply_eq_of_fixes_torsion u₁) fF2).2 hSplit,
    (stabilizer_fixed_closed_subcone E).1.box _ ((co.eqv.perm_apply_eq_of_fixes_torsion u₁).mono (Locality.determined_comp E _)) _ (fF2.mono (Locality.determined_comp E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, box_comm, box_comm (S.co _ _ _ _),
      ← (dist_box_and_assoc_of_indep ind.symm hSplit fF2 (co.eqv.perm_apply_eq_of_fixes_torsion u₁) ((symmetric2 j le_rfl).eqv.perm_apply_eq_of_fixes_torsion u₁)).2, box_comm (S.co _ _ _ _),
      S.generator_box_co_eq_smul_partition ok.pf ok.le u₁, ← smul_box, box_comm, ← (partitionElement_pair_of_indep ind).1]
    exact congrArg _ (partitionElement_eq_of_refines (Locality.determined_comp E fun x => (reduce2 p j x, model_integral_le_pow p n j x))
      fun _ _ e => bij.1 e)
  · have lower := inner_box_left_of_compatible (S.G γ n j' E) (S.co γ lam j (reduce2 p j ∘ E)) (lam • partitionValue W (model_integral_le_pow p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [inner_comm _ (partitionValue W E), S.gram_partition_generator ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.gram_generator_co ok.pf ok.le h u₁, gram_eq_zero_of_indep ind ((symmetric2 j' h).outputNode _ u₁) ((symmetric2 j' h).eqv.perm_apply_eq_of_fixes_torsion u₁) fF2] at lower
    linarith

theorem exists_supported_basis_opposite (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    Filtration2.IsOpposite (S.G γ (m + 1) j (coordForm ι (basisVector l : LevelVector p m))) o ∧ InFixedPolar o ∧ SupportedOn {shiftedName p m ι l} o ∧
      ∀ j' ≤ j, Filtration2.CancelsOnSteps (S.G γ (m + 1) j (coordForm ι (basisVector l : LevelVector p m))) o (S.G γ (m + 1) j' (coordForm ι (basisVector l : LevelVector p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.exists_fixed_partition_complement ok hj (nondegenerate_basis (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.up_symmetric ok.pf (h.trans hj)).eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_basis (ι := ι) (l := l))).on copySupport_singleton_is_basis_form.ge
  obtain ⟨of_equiv2, hN', hGenerated, eval_pairing_cancels⟩ := opposite_of_add_eq_smul_top ⟨hN, fix.on copySupport_singleton_is_basis_form.ge⟩ (on j le_rfl) (by rw [sum, copySupport_singleton_is_basis_form.top])
  refine ⟨_, of_equiv2, hN', by simpa [SignedDigitExpansion.On2, SignedDigitExpansion.copySupport] using hGenerated, fun j' h => eval_pairing_cancels _ (on j' h) ?_⟩
  rw [copySupport_singleton_is_basis_form.top]
  exact prod j' h

theorem sum_co_split_erase (hl : l < d) :
    (coneSum (Finset.range d) fun k => S.co γ lam (m + 1) (coordForm ι (basisVector k : LevelVector p m))) =
      S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m)) ⊞₂
        coneSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (coordForm ι (basisVector k : LevelVector p m)) := by
  have co := S.co_symmetric ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flatSubcone_of_indep (nondegenerate_family_iff.1 (nondegenerate_of_basis_images (ι := ι) (1 : LinearGroup p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (coordForm ι (basisVector k : LevelVector p m))) fun k => ⟨co.outputNode _ nondegenerate_basis, co.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact finset_box_sum_insert_of_flat flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem supported_outside_of_tail_and_mem (hl : l < d) (eventually_low_gap_top : ∀ k, d ≤ k → basisVector k ∈ N) (mem : basisVector l ∈ N) :
    SupportedOn (outsideOutputs p m ι l d) (S.extendedRep γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := outsideOutputs p m ι l d
  set E := coordForm ι (basisVector l : LevelVector p m)
  have hFG3 : N₀.FG := fg_of_le (low_fg d) (inf_le_left.trans inf_le_right)
  have line : linearCombo (basisVector l) (m + 1) ≤ N ⊓ low p m d := by
    rw [linePoint_full, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (linearCombo (basisVector l : LevelVector p m) (m + 1)) (hyp 1 l) := linePoint_full (basisVector l : LevelVector p m) ▸ isCompl_span_hyp 1 l
  have split : S.finiteBlockFiltration γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.finiteBlockFiltration γ ι N₀ := by
    rw [← S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image le_rfl, S.box_finiteBlock_eq_sup_inf ok.pf (linePoint_fg _ _) hFG3,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.finiteBlockFiltration_bot ok.pf, box_zero, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.co_symmetric ok.pf lam (m + 1)
  have top := S.up_symmetric ok.pf (le_refl (m + 1))
  have sum := S.generator_box_co_eq_smul_partition ok.pf ok.le (nondegenerate_basis (ι := ι) (l := l) (m := m))
  have hFSub : Invariant2 (restrictTo J) (S.finiteBlockFiltration γ ι N₀) := (S.finiteBlockFiltration_properties ok.pf hFG3).2.1.mono
    (SupportedStabilizerProjections.determinedBy_restrict_of_dependsOn (block_forms_depend_on_outsideOutputs (inf_le_left.trans inf_le_right) inf_le_right))
  set C := coneSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (coordForm ι (basisVector k : LevelVector p m))
  have hFixC : Invariant2 (restrictTo J) C := (stabilizer_fixed_closed_subcone _).1.coneSum fun k hk => (co.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis).mono
    (SupportedStabilizerProjections.determinedBy_restrict_of_dependsOn (basis_form_dependsOn_of_mem
      (mem_outsideOutputs_of_ne (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have hDependsSingleton : DependsOn E ({shiftedName p m ι l} : Finset CoordSlot) := basis_form_dependsOn_of_mem (Finset.mem_singleton_self _)
  have ind : Indep E (restrictTo J) := indep_of_disjoint_supports hDependsSingleton (Locality.restrict_dependsOn J) disjoint_singleton_outsideOutputs
  have o := ((partition_index_opposite (W := W) (initialCoordSet (p ^ (m + 1)) ι d)).smul lam).symm
  have hOfFixed : ∀ {y : W.M.F}, Invariant2 E y → SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) y := fun h =>
    (h.supported_on_of_depends_on hDependsSingleton).mono (outsideOutputs_union_singleton hl ▸ Finset.subset_union_right)
  have hCancel : ∀ {y : W.M.F}, Invariant2 (restrictTo J) y → SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) y := fun h =>
    (h.supported_on_of_depends_on (Locality.restrict_dependsOn J)).mono (Finset.erase_subset _ _)
  have admissibleMultiplicityFamilies := fun {y : W.M.F} (h : SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) y) =>
    ((partition_index_opposite _).compatible_smul_pair h.eval_pairing_cancels lam).symm
  have cone := (supported_on_closed_subcone (X := W.M.F) (initialCoordSet (p ^ (m + 1)) ι d)).1
  have hBoxFixed := (stabilizer_fixed_closed_subcone _).1.box _ hFSub _ hFixC
  have hPartitionFixed : Invariant2 E (lam • partitionValue W E) := (stabilizer_fixed_closed_subcone _).1.smul lam _ (partitionElement_fixedByStabilizer ⟨_, hDependsSingleton⟩)
  have drop : indexElement W J = partitionValue W E ⊞₂ indexElement W (initialCoordSet (p ^ (m + 1)) ι d) := by
    rw [indexElement_eq_box_union disjoint_singleton_outsideOutputs.symm, outsideOutputs_union_singleton hl, ← copySupport_singleton_is_basis_form.top]
    rfl
  rw [S.extendedRep_eq ok eventually_low_gap_top, split, tailPart, S.sum_co_split_erase ok hl,
    ← o.box_assoc_of_compatible (admissibleMultiplicityFamilies (cone.box _ (hOfFixed (top.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis)) _ (hCancel hFSub)))
      (admissibleMultiplicityFamilies (cone.box _ (hOfFixed (co.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis)) _ (hCancel hFixC))),
    (indep_product_formulas ind (top.outputNode _ nondegenerate_basis) (co.outputNode _ nondegenerate_basis) (sum ▸ (polar_partitionElement ⟨_, hDependsSingleton⟩).smul lam)
      (top.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis) (co.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis) hFSub hFixC).2.2, sum, box_comm (lam • partitionValue W E),
    o.box_assoc_of_compatible (admissibleMultiplicityFamilies (hCancel hBoxFixed)) (admissibleMultiplicityFamilies (hOfFixed hPartitionFixed)), ← smul_box, ← drop]
  exact (supported_on_closed_subcone J).1.box _ (hBoxFixed.supported_on_of_depends_on (Locality.restrict_dependsOn J)) _
    ((supported_on_closed_subcone J).1.smul lam _ (SupportedStabilizerProjections.supported_index_element J))

theorem exists_supported_outsideOutputs (h : compatibleAt 1 l N) : ∃ d, SupportedOn (outsideOutputs p m ι l d) (S.extendedRep γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    exact ⟨d, S.extendedRep_of_fg fg ▸ (S.finiteBlockFiltration_properties ok.pf fg).2.1.supported_on_of_depends_on (block_forms_depend_on_outsideOutputs hd le)⟩
  · obtain ⟨d, eventually_low_gap_top, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.supported_outside_of_tail_and_mem ok hl eventually_low_gap_top mem⟩

end Scheme2
end AuxiliaryTheory.CoordinateModels
