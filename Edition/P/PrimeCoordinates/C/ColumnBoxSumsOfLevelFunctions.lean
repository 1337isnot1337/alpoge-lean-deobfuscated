/- Reading edition
Defines box sums of a level function over column coordinate forms, shows they depend only
on the spanned submodule, lie in fixed polar cones, and compute Gram pairings against
signed coordinate sums.
-/

module

public import P.PrimeCoordinates.S.SignedCoordinateSumsForShears
import P.Auxiliary.F.FiniteSumsInFlatMetricSubcones

@[expose] public section

open Filter
open scoped NNReal BigOperators Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {ι : ℕ ↪ ℕ} {g g' : LinearGroup p j} {d : ℕ} {s s' : Finset ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem sum_term_eq_triple_form {q : ℕ} (a : ℕ →₀ ZMod q) (ω : SampleDomain) :
    tripleForm q ι a ω = Finsupp.linearCombination (ZMod q) (fun l => coord2 q (ι l) ω) a := rfl

theorem linearIndependent_group_columns {R : Type} [CommRing R] (g : finitaryLinearGroup R) (s : Finset ℕ) :
    LinearIndependent R fun l : s => g.1 (Finsupp.single l 1) := by
  have all := (Finsupp.linearIndependent_single_one R ℕ).map' g.1.toLinearMap g.1.ker
  exact all.comp (fun l : s => l.1) Subtype.val_injective

theorem exists_matrix_coordinate_vectors {R : Type} [CommRing R] [Nontrivial R] {g g' : finitaryLinearGroup R}
    (e : Submodule.span R ((fun l => g.1 (Finsupp.single l 1)) '' s) =
      Submodule.span R ((fun l => g'.1 (Finsupp.single l 1)) '' s')) : ∃ (i : s ≃ s') (M : Matrix s s R),
      IsUnit M ∧ ∀ α, g'.1 (Finsupp.single (i α) 1) = ∑ β, M α β • g.1 (Finsupp.single β 1) := by
  rw [Set.image_eq_range, Set.image_eq_range] at e
  let b := Module.Basis.span (linearIndependent_group_columns g s)
  let b' := (Module.Basis.span (linearIndependent_group_columns g' s')).map (LinearEquiv.ofEq _ _ e.symm)
  let c := b'.reindex (b.indexEquiv b').symm
  refine ⟨b.indexEquiv b', (b.toMatrix c)ᵀ, ?_, fun α => ?_⟩
  · have := b.invertibleToMatrix c
    exact (Matrix.isUnit_transpose _).2 (isUnit_of_invertible _)
  · have := congrArg Subtype.val (b.sum_toMatrix_smul_self c α)
    simpa [b, b', c] using this.symm

theorem span_columns_eq_of_supported (hg : finitaryLinearGroup.Support2 g d) : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' Finset.range d) =
    Submodule.span (ZMod (p ^ (j + 1))) (survives (1 : LinearGroup p j) '' Finset.range d) := by
  set N := Finsupp.supported (ZMod (p ^ (j + 1))) (ZMod (p ^ (j + 1))) (Finset.range d : Set ℕ)
  have one : Submodule.span _ (survives (1 : LinearGroup p j) '' Finset.range d) = N := (Finsupp.supported_eq_span_single _ _).symm
  have map : Submodule.span _ (survives g '' Finset.range d) = N.map g.1.toLinearMap := by
    rw [← one, Submodule.map_span, Set.image_image]
    rfl
  have le : N.map g.1.toLinearMap ≤ N := by
    rw [← map, Submodule.span_le]
    rintro _ ⟨l, hl, rfl⟩
    exact Finset.coe_subset.2 (hg.2 l (by simpa using hl))
  have fin : (N : Set (LevelVector p j)).Finite := Finite.of_equiv _ (Finsupp.supportedEquivFinsupp _).symm.toEquiv
  have maps : Set.MapsTo g.1 N N := fun a ha => le ⟨a, ha, rfl⟩
  rw [map, one]
  exact le_antisymm le ((fin.injOn_iff_bijOn_of_mapsTo maps).1 g.1.injective.injOn).surjOn

omit [Fact p.Prime] in
theorem determinedBy_coord_forms_of_mem_span {a : LevelVector p j} (ha : a ∈ Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s)) :
    determinedBy (tripleForm _ ι a) fun ω (l : s) => left_supplement_of_base ι g l ω := fun ω ω' e => by
  rw [sum_term_eq_triple_form, sum_term_eq_triple_form]
  refine LinearMap.eqOn_span' ?_ ha
  rintro _ ⟨l, hl, rfl⟩
  exact congrFun e ⟨l, hl⟩

theorem nondegenerate_unit_matrix_transform {R : Type} [CommRing R] [Fintype R] {E : σ → SampleDomain → R} (hE : Uniform2 fun ω α => E α ω)
    {M : Matrix σ σ R} (hM : IsUnit M) : Uniform2 fun ω α => ratio_scalar_descends (M α) E ω :=
  hE.comp (uniform_fibers_surjective_add_hom M.mulVecLin.toAddMonoidHom (Matrix.mulVec_surjective_iff_isUnit.2 hM))
theorem nondegenerate_fin_two_iff_pair {R : Type} [AddCommGroup R] [Fintype R] {E : σ → SampleDomain → R} (hE : Uniform2 fun ω α => E α ω) {a b : σ}
    (hab : a ≠ b) : Uniform2 (pair2 (E a) (E b)) :=
  hE.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom _ a).prod (Pi.evalAddMonoidHom _ b)) fun c =>
    ⟨fun α => if α = a then c.1 else c.2, by simp [hab.symm]⟩)

structure MassNormalizedLevel (x : LevelFunction W (j + 1)) (m : ℝ) : Prop where
  symmetric2 : EquivariantPolarFamily x
  flat : Le x x
  le_partition : Le x (partitionValue W)
  unit : ∀ (β : (ZMod (p ^ (j + 1)))ˣ) E, Uniform2 E → x (fun ω => β * E ω) = x E
  mass : ∀ E, Uniform2 E → pairing2 (partitionValue W E) (x E) = m
def V (ι : ℕ ↪ ℕ) (x : LevelFunction W (j + 1)) (g : LinearGroup p j) (s : Finset ℕ) : W.M.F := coneSum s fun l => x (left_supplement_of_base ι g l)

variable {x y : LevelFunction W (j + 1)} {m : ℝ}
theorem rho_smul_columnBox (hx : Eqv x) (g' : LinearGroup p j) : rho2 _ ι g' • V ι x g s = V ι x (g' * g) s := by
  rw [V, smul_finset_box_sum]
  exact finsetBoxSum_congr fun l _ => by rw [hx _ _ (nondegenerate_coord_form ι g l), rename_coord_form_mul]
theorem supportedOn_columnBox (hx : Eqv x) (hg : finitaryLinearGroup.Support2 g d) : SupportedOn (initialCoordSet (p ^ (j + 1)) ι d) (V ι x g (Finset.range d)) :=
  (supported_on_closed_subcone _).1.coneSum fun l hl =>
    (hx.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_form ι g l)).supported_on_of_depends_on (linear_form_dependsOn_initial ι (hg.2 l (Finset.mem_range.1 hl)))

variable [W.IsDense]
theorem growth_up_massNormalized {D : WeightedSupportSystem W} {η l : ℝ} (h : Orthogonal2 p η l) {G : LevelFunction W j} (hG : Good D η l j G) :
    MassNormalizedLevel (G.up (j + 1)) (j * dyadicScale η) :=
  let ⟨a, b, c, d, e, _⟩ := hG.up_properties h j.le_succ
  ⟨a, b, c, d, e⟩

theorem exists_flat_coordinate_representation (hx : EquivariantPolarFamily x) {E : σ → SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 fun ω α => E α ω) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ α, x (E α) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InFixedPolar y :=
  let ⟨one, ind⟩ := nondegenerate_family_iff.1 hE
  exists_flatSubcone_of_indep ind fun α => ⟨hx.outputNode _ (one α), hx.eqv.perm_apply_eq_of_fixes_torsion (one α)⟩

theorem box_sum_invariant_unit_matrix (hx : MassNormalizedLevel x m) {E : σ → SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 fun ω α => E α ω)
    {M : Matrix σ σ (ZMod (p ^ (j + 1)))} (hM : IsUnit M) :
    (coneSum Finset.univ fun α => x (ratio_scalar_descends (M α) E)) = coneSum Finset.univ fun α => x (E α) := by
  let P : Matrix σ σ (ZMod (p ^ (j + 1))) → Prop := fun M =>
    IsUnit M ∧ (coneSum Finset.univ fun α => x (ratio_scalar_descends (M α) E)) = coneSum Finset.univ fun α => x (E α)
  have add : ∀ (n : ℕ) M a b, a ≠ b → P M → P (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
    rintro n M a b hab ⟨unit, e⟩
    have unit' : IsUnit (M.updateRow a (M a + (n : ZMod (p ^ (j + 1))) • M b)) := by
      rwa [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_add_smul_self _ hab, ← Matrix.isUnit_iff_isUnit_det]
    obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_coordinate_representation hx.symmetric2 (nondegenerate_unit_matrix_transform hE unit)
    obtain ⟨tangentSet, hMemImage, mem', -⟩ := exists_flat_coordinate_representation hx.symmetric2 (nondegenerate_unit_matrix_transform hE unit')
    have row : ratio_scalar_descends (M a + (n : ZMod (p ^ (j + 1))) • M b) E = fun ω => ratio_scalar_descends (M a) E ω + n • ratio_scalar_descends (M b) E ω := by
      funext ω
      simp [ratio_scalar_descends, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨unit', Eq.trans ?_ e⟩
    rw [flat.finsetBoxSum_split_pair hab mem, hMemImage.finsetBoxSum_split_pair hab mem', Matrix.updateRow_self, Matrix.updateRow_ne hab.symm, row,
      hx.flat.shift_nsmul hx.symmetric2.eqv hx.symmetric2.eqv n (nondegenerate_fin_two_iff_pair (nondegenerate_unit_matrix_transform hE unit) hab)]
    refine congrArg _ (finsetBoxSum_congr fun c hc => ?_)
    rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc))]
  refine (matrix_induction_of_block_zero_mod_p ∅ P ⟨isUnit_one, finsetBoxSum_congr fun a _ => congrArg x (funext fun ω => ?_)⟩ ?_
    (fun M a b hab _ h => by simpa using add 1 M a b hab h) (add p) M hM (by simp)).2
  · simp [ratio_scalar_descends, Matrix.one_apply]
  · rintro M a β ⟨unit, e⟩
    refine ⟨?_, Eq.trans (finsetBoxSum_congr fun c _ => ?_) e⟩
    · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
      exact β.isUnit.mul ((Matrix.isUnit_iff_isUnit_det M).1 unit)
    · rcases eq_or_ne c a with rfl | hc
      · rw [Matrix.updateRow_self, ← hx.unit β _ ((nondegenerate_family_iff.1 (nondegenerate_unit_matrix_transform hE unit)).1 c)]
        exact congrArg x (funext fun ω => by simp [ratio_scalar_descends, Finset.mul_sum, mul_assoc])
      · rw [Matrix.updateRow_ne hc]

theorem exists_flat_cone_coord_values (hx : EquivariantPolarFamily x) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ l ∈ s, x (left_supplement_of_base ι g l) ∈ 𝒦) ∧ ∀ y ∈ 𝒦, InFixedPolar y :=
  (exists_flat_coordinate_representation hx (nondegenerate_coord_forms_finset ι g s)).imp fun _ h => ⟨h.1, fun l hl => h.2.1 ⟨l, hl⟩, h.2.2⟩

theorem columnBox_eq_of_span_eq (hx : MassNormalizedLevel x m)
    (e : Submodule.span (ZMod (p ^ (j + 1))) (survives g '' s) = Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' s')) :
    V ι x g s = V ι x g' s' := by
  have : Fact (1 < p ^ (j + 1)) := ⟨twice_last_radius_le_twice_total p j⟩
  obtain ⟨i, M, hM, row⟩ := exists_matrix_coordinate_vectors e
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_cone_coord_values hx.symmetric2 ι g s
  obtain ⟨tangentSet, hMemImage, mem', -⟩ := exists_flat_cone_coord_values hx.symmetric2 ι g' s'
  have left : V ι x g s = coneSum Finset.univ fun α : s => x (left_supplement_of_base ι g α) :=
    flat.cone_sum_eq_of_inner_sum_eq mem (fun α _ => mem α α.2) fun z _ => (Finset.sum_coe_sort s fun l => pairing2 z (x (left_supplement_of_base ι g l))).symm
  have right : V ι x g' s' = coneSum Finset.univ fun α : s => x (left_supplement_of_base ι g' (i α)) :=
    hMemImage.cone_sum_eq_of_inner_sum_eq mem' (fun α _ => mem' _ (i α).2) fun z _ =>
      (Finset.sum_coe_sort s' fun l => pairing2 z (x (left_supplement_of_base ι g' l))).symm.trans
        (i.sum_comp fun α => pairing2 z (x (left_supplement_of_base ι g' α))).symm
  rw [left, right, ← box_sum_invariant_unit_matrix hx (nondegenerate_coord_forms_finset ι g s) hM]
  refine finsetBoxSum_congr fun α _ => congrArg x (funext fun ω => ?_)
  rw [left_supplement_of_base, survives, row, sum_term_eq_triple_form, map_sum]
  simp only [_root_.map_smul, smul_eq_mul]
  rfl
theorem columnBox_one_eq (hx : MassNormalizedLevel x m) (hg : finitaryLinearGroup.Support2 g d) : V ι x 1 (Finset.range d) = V ι x g (Finset.range d) :=
  columnBox_eq_of_span_eq hx (span_columns_eq_of_supported hg).symm

theorem columnBox_inFixedPolar (hx : EquivariantPolarFamily x) : InFixedPolar (V ι x g s) :=
  let ⟨_, flat, mem, outputNode⟩ := exists_flat_cone_coord_values hx ι g s
  outputNode _ (flat.finsetBoxSum_mem mem)
theorem columnBox_mem_polar (hx : Eqv x) : V ι x g s ∈ IsFiberStable W ι g :=
  fixedPolar_isCone.coneSum fun l _ => mem_polar_of_fixedByStabilizer (hx.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_form ι g l))

theorem gram_columnBox_of_fixed (hx : EquivariantPolarFamily x) {i : ℕ} (hi : i ∈ s) {u : W.M.F} (hu : Invariant2 (left_supplement_of_base ι g i) u) :
    pairing2 (V ι x g s) u = pairing2 (x (left_supplement_of_base ι g i)) u := by
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flat_cone_coord_values hx ι g s
  have split : V ι x g s = V ι x g (s.erase i) ⊞₂ x (left_supplement_of_base ι g i) := by
    rw [box_comm, V, V, ← finset_box_sum_insert_of_flat (u := fun l => x (left_supplement_of_base ι g l)) flat (Finset.notMem_erase i s)
      (by rwa [Finset.insert_erase hi]), Finset.insert_erase hi]
  have ind : Indep (fun ω (l : s.erase i) => left_supplement_of_base ι g l ω) (left_supplement_of_base ι g i) :=
    (indep_coord_forms_of_disjoint ι g (Finset.disjoint_singleton_right.2 (Finset.notMem_erase i s))).mono (fun _ _ e => e)
      fun _ _ e => congrFun e ⟨i, Finset.mem_singleton_self i⟩
  have fix : Invariant2 (fun ω (l : s.erase i) => left_supplement_of_base ι g l ω) (V ι x g (s.erase i)) :=
    (stabilizer_fixed_closed_subcone _).1.coneSum fun l hl => (hx.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_form ι g l)).mono fun _ _ e => congrFun e ⟨l, hl⟩
  have := (indep_product_formulas ind (x' := 0) (columnBox_inFixedPolar hx) (fun _ _ => (inner_zero_left2 _).le) (by simpa using columnBox_inFixedPolar hx) fix
    (stabilizer_fixed_closed_subcone _).1.zero (hx.eqv.perm_apply_eq_of_fixes_torsion (nondegenerate_coord_form ι g i)) hu).2.1
  rw [split, ← zero_box u, this, inner_zero_right2, zero_add, zero_box]

theorem gram_columnBox_signedSum (hx : MassNormalizedLevel x m) {β : ℕ →₀ ℝ} (hβ : β.support ⊆ s) :
    pairing2 (V ι x g s) (signedCoordinateSum W ι g β) = (β.sum fun _ b => b) * m := by
  rw [(represents_signedCoordinateSum ι g β).inner_eq_integral_mul _ (columnBox_mem_polar hx.symmetric2.eqv), Finsupp.sum_mul]
  refine Finsupp.sum_congr fun l hl => ?_
  rw [(coord_expansion_is_form ι g l).top, gram_columnBox_of_fixed hx.symmetric2 (hβ hl) (partitionElement_fixedByStabilizer (nondegenerate_coord_form ι g l).1), inner_comm,
    hx.mass _ (nondegenerate_coord_form ι g l)]

theorem signedCoordinateSum_eq_columnBox_partition : signedCoordinateSum W ι g (∑ l ∈ s, Finsupp.single l 1) = V ι (partitionValue W) g s := by
  refine (represents_signedCoordinateSum ι g _).unique2 (RepresentsWithOpposite.coneSum fixedPolar_isCone fun l _ => ?_) fun z _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm
  have := represents_signedCoordinateSum (W := W) ι g (Finsupp.single l (1 : ℝ≥0))
  rwa [signedCoordinateSum_single_nonneg, one_smul] at this

theorem box_sum_box_of_nondegenerate (hx : EquivariantPolarFamily x) (hy : EquivariantPolarFamily y) {A B : ℕ → SampleDomain → ZMod (p ^ (j + 1))}
    (h : Uniform2 (pair2 (fun ω (l : s) => A l ω) fun ω (l : s) => B l ω)) :
    (coneSum s fun l => x (A l)) ⊞₂ (coneSum s fun l => y (B l)) = coneSum s fun l => x (A l) ⊞₂ y (B l) := by
  have sum : Uniform2 fun ω (α : s ⊕ s) => Sum.elim (fun l : s => A l) (fun l : s => B l) α ω := by
    convert h.comp (uniform_fibers_equiv (Equiv.sumArrowEquivProdArrow s s _).symm) using 1
    funext ω α
    cases α <;> rfl
  obtain ⟨one, ind⟩ := nondegenerate_family_iff.1 sum
  obtain ⟨𝒦, flat, mem, -⟩ := exists_flatSubcone_of_indep ind (x := Sum.elim (fun l : s => x (A l)) fun l : s => y (B l)) (by
    rintro (l | l)
    exacts [⟨hx.outputNode _ (one (.inl l)), hx.eqv.perm_apply_eq_of_fixes_torsion (one (.inl l))⟩, ⟨hy.outputNode _ (one (.inr l)), hy.eqv.perm_apply_eq_of_fixes_torsion (one (.inr l))⟩])
  exact (flat.finsetBoxSum_box (fun l hl => mem (.inl ⟨l, hl⟩)) fun l hl => mem (.inr ⟨l, hl⟩)).symm

theorem shear_smul_columnBox_box (hx : MassNormalizedLevel x m) {τ : RenamingGroup} (hτ : IsPairShear (p ^ (j + 1)) (Finset.range d) τ) :
    τ • V evenEmbedding x 1 (Finset.range d) ⊞₂ partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) =
      V oddEmbedding x 1 (Finset.range d) ⊞₂ partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) evenEmbedding d)) := by
  have one : finitaryLinearGroup.Support2 (1 : LinearGroup p j) d := ⟨fun _ _ => rfl, fun l hl =>
    Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 hl))⟩
  have co : ∀ ι l, left_supplement_of_base ι (1 : LinearGroup p j) l = coord2 _ (ι l) := linear_form_single_one
  have hRangeImage := nondegenerate_pair_swap (nondegenerate_even_odd_coords (twice_last_radius_le_twice_total p j) (Finset.range d))
  have hTauSmulEven : τ • V evenEmbedding x 1 (Finset.range d) =
      coneSum (Finset.range d) fun l => x fun ω => coord2 _ (oddEmbedding l) ω + coord2 _ (evenEmbedding l) ω := by
    rw [V, smul_finset_box_sum]
    refine finsetBoxSum_congr fun l hl => ?_
    rw [hx.symmetric2.eqv _ _ (nondegenerate_coord_form evenEmbedding 1 l), co, (hτ.2 l hl).1]
    simp only [add_comm]
  rw [hTauSmulEven, ← (signedCoordinateSum_range_of_supported one).1, signedCoordinateSum_eq_columnBox_partition, V, V]
  simp only [co]
  rw [box_sum_box_of_nondegenerate (A := fun l => coord2 _ (oddEmbedding l)) hx.symmetric2 partition_equivariant_polar hRangeImage,
    box_sum_box_of_nondegenerate (A := fun l ω => coord2 _ (oddEmbedding l) ω + coord2 _ (evenEmbedding l) ω) hx.symmetric2 partition_equivariant_polar (nondegenerate_update_unimodular hRangeImage)]
  refine finsetBoxSum_congr fun l _ => hx.le_partition _ _ ?_
  exact nondegenerate_fin_two_iff_pair (nondegenerate_coord_family (twice_last_radius_le_twice_total p j) ⟨![oddEmbedding l, evenEmbedding l], by simp [Function.Injective, Fin.forall_fin_two,
    evenEmbedding_ne_oddEmbedding, (evenEmbedding_ne_oddEmbedding l l).symm]⟩) (zero_ne_one' (Fin 2))

end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
