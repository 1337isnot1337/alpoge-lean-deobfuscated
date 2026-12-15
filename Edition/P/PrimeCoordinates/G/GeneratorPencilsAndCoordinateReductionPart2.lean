/- Reading edition
Reduces generator coefficients modulo p and shows that the two reduced generators are
linearly independent. It builds pencil changes of generators over projective points and
derives nondegeneracy and renaming normal forms for generator pairs.
-/

module

public import P.PrimeCoordinates.G.GrowthMatchingClosureLemmasPart2

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveGram

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

private theorem slot_compression_zero_eq_cast_hom2 (x : ZMod (p ^ (j + 1))) :
    slotCompression p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ((x.val / p ^ 0 : ℕ) : ZMod p) = _
  rw [pow_zero, Nat.div_one, ZMod.castHom_apply, ZMod.cast_eq_val]

private theorem reduceCoeffs_smul (c : ZMod (p ^ (j + 1))) (a : LevelVector p j) :
    reduceCoeffs (c • a) = slotCompression p 0 c • reduceCoeffs a :=
  Finsupp.ext fun _ => digit_zero_mul _ _

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem reduce_coeffs_add (a b : LevelVector p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b :=
  Finsupp.ext fun _ => digit_zero_add _ _

theorem reduce_coeffs_smul (s : ZMod p) (a : LevelVector p j) :
    reduceCoeffs ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduceCoeffs a := by
  rw [reduceCoeffs_smul, slot_compression_zero_eq_cast_hom2, map_natCast, ZMod.natCast_zmod_val]

theorem reduce_coeffs_basis (i : ℕ) : reduceCoeffs (basisVector i : LevelVector p j) = Finsupp.single i 1 := by
  ext m; simp [reduceCoeffs, basisVector, Finsupp.single_apply, slot_compression_zero_eq_cast_hom2]

private theorem reduction_choose_single_eq (g : LinearGroup p j) (l : ℕ) :
    ((exists_surjective_group_reduction (p := p) (n := j)).choose g : (ℕ →₀ ZMod p) ≃ₗ[ZMod p] (ℕ →₀ ZMod p))
      (Finsupp.single l 1) = reduceCoeffs (survives g l) := by
  rw [← reduce_coeffs_basis]; exact (exists_surjective_group_reduction (p := p) (n := j)).choose_spec.2.1 g _

private theorem reduceCoeffs_survives_ne_zero (g : LinearGroup p j) (l : ℕ) : reduceCoeffs (survives g l) ≠ 0 := by
  rw [← reduction_choose_single_eq]
  exact fun e => Finsupp.single_ne_zero.2 one_ne_zero
    (((exists_surjective_group_reduction (p := p) (n := j)).choose g).1.map_eq_zero_iff.1 e)

theorem generator_forms_independent (g : LinearGroup p j) : LinearIndependent (ZMod p) ![reduceCoeffs (survives g 0), reduceCoeffs (survives g 1)] := by
  have hs : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ℕ →₀ ZMod p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => by
      simpa using And.intro (congrArg (· 0) e) (congrArg (· 1) e)
  convert hs.map' ((exists_surjective_group_reduction (p := p) (n := j)).choose g).1.toLinearMap
    ((exists_surjective_group_reduction (p := p) (n := j)).choose g).1.ker using 1
  ext1 i; fin_cases i <;> exact (reduction_choose_single_eq g _).symm

def companionPoint : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty

theorem ne_companion_point (s : OnePoint (ZMod p)) : s ≠ companionPoint s := by
  induction s using OnePoint.rec <;> simp [companionPoint]

theorem pencil_companion_independent {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![pencilLine p d d' s, pencilLine p d d' (companionPoint s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [pencilLine, companionPoint] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h

theorem pencil_line_ne_zero {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d'])
    (s : OnePoint (ZMod p)) :
    pencilLine p d d' s ≠ 0 :=
  (pencil_companion_independent h s).ne_zero 0

structure ProjectiveGeneratorChange (g g' : LinearGroup p j) (s : OnePoint (ZMod p)) : Prop where
  line : evenLinearForm (survives g' 0) = projectiveForm (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s
  evenForm_eq : evenLinearForm (survives g' 1) = projectiveCompanion (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1)) s
  coeff_zero_eq3 : reduceCoeffs (survives g' 0) = pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) s
  coeff_one_eq : reduceCoeffs (survives g' 1) = pencilLine p (reduceCoeffs (survives g 0)) (reduceCoeffs (survives g 1)) (companionPoint s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (survives g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (survives g '' ({0, 1} : Finset ℕ))

theorem exists_projective_generator_change (g : LinearGroup p j) (s : OnePoint (ZMod p)) : ∃ g', ProjectiveGeneratorChange g g' s := by
  have h := generator_forms_independent g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', hg⟩ := exists_uniform_realization ![survives g 1, survives g 0]
      (by convert LinearIndependent.pair_symm_iff.1 h using 1; ext1 i; fin_cases i <;> rfl)
      Fin.valEmbedding
    have e₀ : survives g' 0 = survives g 1 := hg 0
    have e₁ : survives g' 1 = survives g 0 := hg 1
    refine ⟨g', congrArg evenLinearForm e₀, congrArg evenLinearForm e₁, congrArg reduceCoeffs e₀, by simp [e₁, pencilLine, companionPoint], ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
      e₀, e₁, Set.pair_comm]
  | coe s =>
    have hReductionOfLinearCombination : reduceCoeffs (survives g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • survives g 1) =
        reduceCoeffs (survives g 0) + s • reduceCoeffs (survives g 1) := by
      rw [reduce_coeffs_add, reduce_coeffs_smul]
    obtain ⟨g', hg⟩ := exists_uniform_realization ![survives g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • survives g 1, survives g 1]
      (by
        convert (LinearIndependent.pair_add_smul_left_iff s).2 h using 1
        ext1 i; fin_cases i
        · exact hReductionOfLinearCombination
        · rfl)
      Fin.valEmbedding
    have e₀ : survives g' 0 = survives g 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • survives g 1 := hg 0
    have e₁ : survives g' 1 = survives g 1 := hg 1
    refine ⟨g', ?_, congrArg evenLinearForm e₁, (congrArg reduceCoeffs e₀).trans hReductionOfLinearCombination, congrArg reduceCoeffs e₁, ?_⟩
    · rw [e₀, evenLinearForm, linear_form_add, linear_form_smul]
      rfl
    · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
        e₀, e₁]
      apply le_antisymm <;>
        rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
        simp only [SetLike.mem_coe, Submodule.mem_span_pair]
      · exact ⟨⟨1, _, by rw [one_smul]⟩, 0, 1, by simp⟩
      · exact ⟨⟨1, -((s.val : ℕ) : ZMod (p ^ (j + 1))), by simp⟩, 0, 1, by simp⟩

omit [Fact p.Prime] in
theorem unit_generator_basis_vector (i : ℕ) : evenLinearForm (survives (1 : LinearGroup p j) i) = coord2 (p ^ (j + 1)) (evenEmbedding i) :=
  linear_form_single_one evenEmbedding i

theorem nondegenerate_transformed_pair (g : LinearGroup p j) : Uniform2 (pair2 (evenLinearForm (survives g 0)) (evenLinearForm (survives g 1))) :=
  Locality.nondegenerate_comp_equiv (nondegenerate_of_independent_mod_p evenEmbedding ![survives g 0, survives g 1] (by
    convert generator_forms_independent g using 1; ext1 i; fin_cases i <;> rfl))
    (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1)))

theorem nondegenerate_lifted_coord (g : LinearGroup p j) (i : ℕ) : Uniform2 (evenLinearForm (survives g i)) :=
  (nondegenerate_family_iff.1 (nondegenerate_of_independent_mod_p evenEmbedding (fun _ : Fin 1 => survives g i)
    (linearIndependent_unique_iff.2 (reduceCoeffs_survives_ne_zero g i)))).1 0

theorem exists_renaming_of_fiberCount_eq {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂)) :
    ∃ σ : RenamingGroup, rename2 σ E₁ = evenLinearForm (survives (1 : LinearGroup p j) 0) ∧ rename2 σ E₂ = evenLinearForm (survives (1 : LinearGroup p j) 1) :=
  Locality.conj_pair hE.1 (nondegenerate_transformed_pair 1).1
    (Locality.same_law_of_nondegenerate hE (nondegenerate_transformed_pair 1))

private theorem coord_dependsOn_digitIndex (q l : ℕ) : DependsOn (coord2 q l) ({digitIndex q l} : Finset CoordSlot) :=
  fun ω ω' h => by simp only [coord2, h (digitIndex q l) (by simp)]

theorem exists_rename_pair_and_independent {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))} (hE : Uniform2 (pair2 E₁ E₂))
    {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z) :
    ∃ σ : RenamingGroup, rename2 σ E₁ = evenLinearForm (survives (1 : LinearGroup p j) 0) ∧ rename2 σ E₂ = evenLinearForm (survives (1 : LinearGroup p j) 1) ∧
      DependsOffLevelCoordinates p j (rename2 σ Z) := by
  have hq := two_le_prime_pow_succ p j
  obtain ⟨I₁, hI₁⟩ := hDataZ.2.1
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (I₁.image Prod.snd)
  obtain ⟨k', hk'⟩ :=
    Infinite.exists_notMem_finset ((insert (digitIndex (p ^ (j + 1) + 1) k) I₁).image Prod.snd)
  have hN : p ^ (j + 1) + 1 ≤ Fintype.card
      (Locality.localConfig (insert (digitIndex (p ^ (j + 1) + 1) k) I₁)) := by
    simp only [Locality.localConfig, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_coe_sort _ SizedIndex.size]
    refine le_trans ?_ (Nat.le_of_dvd (Finset.prod_pos fun a _ => by change 0 < a.1 + 2; omega)
      (Finset.dvd_prod_of_mem _ (Finset.mem_insert_self _ _)))
    change _ ≤ p ^ (j + 1) + 1 - 2 + 2; omega
  set J := insert (digitIndex (p ^ (j + 1) + 1) k) I₁ with hIndexJ
  set N := Fintype.card (Locality.localConfig J) with hNDef5
  have hn : digitIndex N k' ∉ J := fun h => hk' (Finset.mem_image_of_mem Prod.snd h)
  have hcard : Fintype.card (Locality.localConfig {digitIndex N k'}) = N :=
    Locality.card_singleton_coordinates (by omega) k'
  let e := Fintype.equivOfCardEq hcard
  have hDigitLocal : (SignedDigitExpansion.copySupport {digitIndex N k'}).Is fun ω => e (restrictTo {digitIndex N k'} ω) :=
    Locality.copySupport_is_iff_ker_eq_agreeOn.2 (by rw [← ker_restrict {digitIndex N k'}]; ext ω ω'; exact e.injective.eq_iff)
  have hDigitNondeg : Uniform2 fun ω => e (restrictTo {digitIndex N k'} ω) := Locality.nondegenerate_of_copySupport_card hDigitLocal hcard
  obtain ⟨g, hRenameAux, -⟩ := Locality.exists_move_disjoint_copies (Finset.disjoint_singleton_left.2 hn)
    hDigitLocal (Locality.copySupport_is_iff_ker_eq_agreeOn.2 (ker_restrict J)) hDigitNondeg (coordinate_restriction_nondegenerate J)
  have hRenamedZDepends : DependsOn (rename2 g Z) ↑({digitIndex N k'} : Finset CoordSlot) := by
    refine Locality.dependsOn_of_determined (Locality.dependsOn_of_copySupport_is hDigitLocal) ?_
    rw [← hRenameAux]
    have hJ' : DependsOn Z (J : Set CoordSlot) :=
      hI₁.mono (Finset.coe_subset.2 (Finset.subset_insert _ _))
    have hf : determinedBy Z (restrictTo J) := fun ω ω' e => hJ' (by
      have e' : (Setoid.ker (restrictTo J)) ω ω' := e
      rw [ker_restrict] at e'; exact fun n hn => congrFun e' ⟨n, hn⟩)
    exact fun ω ω' e => hf _ _ e
  have hEvenFormDepends : ∀ l, DependsOn (evenLinearForm (survives (1 : LinearGroup p j) l)) ↑({digitIndex (p ^ (j + 1)) (evenEmbedding l)} : Finset CoordSlot) :=
    fun l => by rw [unit_generator_basis_vector]; exact coord_dependsOn_digitIndex _ _
  have hsize : N - 2 ≠ p ^ (j + 1) - 2 := by omega
  have hPairIndepRenamedZ : Indep (pair2 (evenLinearForm (survives (1 : LinearGroup p j) 0)) (evenLinearForm (survives (1 : LinearGroup p j) 1))) (rename2 g Z) := by
    refine indep_of_disjoint_supports (Locality.pair_dependsOn_support (hEvenFormDepends 0) (hEvenFormDepends 1)) hRenamedZDepends
      (Finset.disjoint_singleton_right.2 fun h => ?_)
    rcases Finset.mem_union.1 h with h | h <;>
      exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 h))
  have hU := nondegenerate_transformed_pair (1 : LinearGroup p j)
  obtain ⟨h, hPairRename, hPairRenameAux⟩ := Locality.conj_pair (Loc.pair2 (Uniform2.rename2 hE g).1 ⟨_, hRenamedZDepends⟩)
      (Loc.pair2 hU.1 ⟨_, hRenamedZDepends⟩)
    (Locality.same_law_pair_of_indep (Indep.rename2 hDataZ g) hPairIndepRenamedZ
        (Locality.same_law_of_nondegenerate (Uniform2.rename2 hE g) hU) fun _ => rfl)
  refine ⟨h * g, ?_, ?_, ⟨{digitIndex N k'}, ?_, fun l hl => ?_⟩⟩
  · rw [Locality.rename_mul]; exact congrArg (fun F ω => (F ω).1) hPairRename
  · rw [Locality.rename_mul]; exact congrArg (fun F ω => (F ω).2) hPairRename
  · rw [Locality.rename_mul, hPairRenameAux]; exact hRenamedZDepends
  · exact hsize (congrArg Prod.fst (Finset.mem_singleton.1 hl)).symm

theorem norm_from_zero_rename (σ : RenamingGroup) (x : W.M.F) : norm2 (σ • x) = norm2 x :=
  (congrArg (dist _) (action_zero σ).symm).trans (dist_smul σ x 0)

theorem smul_shifted_step_eq_rename {q y : LevelFunction W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 E₁ E₂)) (σ : RenamingGroup) (s) : σ • component2 q y E₁ E₂ s = component2 q y (rename2 σ E₁)
        (rename2 σ E₂) s := by
  have hl := nondegenerate_shear hE s
  rw [component2, component2, smul_box2, hq σ _ (Locality.nondegenerate_fst_of_pair hl.1),
    hy σ _ (Locality.nondegenerate_snd_of_pair hl.1)]
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]

theorem isAdapted_of_fixed_other_indices {x : LevelFunction W (j + 1)} (hx : Eqv x) (g : LinearGroup p j) : (coordinateExpansion evenEmbedding g 0).IsAdapted W
    (x (evenLinearForm (survives g 1))) := by
  have hq := two_le_prime_pow_succ p j
  have hRenameEvenFormEq : rename2 (rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹ (evenLinearForm (survives g 1)) = evenLinearForm (survives (1 : LinearGroup p j) 1) := by
    rw [← map_inv, evenLinearForm, rho_apply_linear_form evenEmbedding hq]
    congr 1
    show (g⁻¹ * g).1 (basisVector 1) = basisVector 1
    rw [inv_mul_cancel]
    rfl
  change StepsDisjointGenerated W {digitIndex (p ^ (j + 1)) (evenEmbedding 0)} ((rho2 (p ^ (j + 1)) evenEmbedding g)⁻¹ • x (evenLinearForm (survives g 1)))
  rw [hx _ _ (nondegenerate_lifted_coord g 1), hRenameEvenFormEq]
  have hl : SupportedOn {digitIndex (p ^ (j + 1)) (evenEmbedding 1)} (x (evenLinearForm (survives (1 : LinearGroup p j) 1))) :=
    Invariant2.supported_on_of_depends_on (Eqv.perm_apply_eq_of_fixes_torsion hx (nondegenerate_lifted_coord 1 1))
      (by rw [unit_generator_basis_vector]; exact coord_dependsOn_digitIndex _ _)
  refine SupportedOn.agreeOff hl (Finset.disjoint_singleton.2 fun h => ?_)
  exact absurd (congrArg Prod.snd h) (by change 2 * 0 ≠ 2 * 1; omega)

theorem AvoidsLevelCoordinates.agreeOff {y : W.M.F} (hy : AvoidsLevelCoordinates p j y) (i : ℕ) : (coordinateExpansion evenEmbedding (1 : LinearGroup p j) i).IsAdapted W y := by
  obtain ⟨I, hI, hA⟩ := hy
  change StepsDisjointGenerated W {digitIndex (p ^ (j + 1)) (evenEmbedding i)} ((rho2 (p ^ (j + 1)) evenEmbedding 1)⁻¹ • y)
  rw [map_one, inv_one, one_smul]
  exact SupportedOn.agreeOff hI (Finset.disjoint_singleton_left.2 (hA _))

end AuxiliaryTheory.PrimeCoordinates.ProjectiveGram
