/- Reading edition
Proves commutation and orthogonality of boxes with cancelled vectors, transports agreement
off index sets under renamings, and shows tagged matrix limits are moved and flattened
compatibly by group elements.
-/

module

public import P.PrimeCoordinates.L.LimitPairNormsAndGrowth

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}

section TransportedFamily
variable {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {B : TransportedFamily p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : CoordSpace p}
theorem coordinate_form_admissible (i : ℕ) : IsAdmissibleForm p (Finsupp.lapply i) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single i 1),
    (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
theorem orthogonal_of_cancelled (hγ : isAdmissibleWeight p γ) (hy : B.isCancelledAll y) {i : ℕ} (hd : d i ≠ 0) :
    MetricCone.Orthogonal2 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  orthogonal_of_cancelsOnSteps (B.of_equiv2 hγ (coordinate_form_admissible i) hd) ((hy.weight3 hγ).2.2 d _ (coordinate_form_admissible i) hd)
theorem box_comm_of_cancelled (hγ : isAdmissibleWeight p γ) (hy : B.isCancelledAll y) (hy' : B.isCancelledAll y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hd
  rw [box_comm _ y', box_comm y y', MetricCone.Orthogonal2.box_assoc2 (B.of_equiv2 hγ (coordinate_form_admissible i) hi) (orthogonal_of_cancelled hγ hy' hi)
    (orthogonal_of_cancelled hγ hy hi)]
theorem box_interchange_of_cancelled (hγ : isAdmissibleWeight p γ) (hy : B.isCancelledAll y) (hy' : B.isCancelledAll y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have ne : d' ≠ 0 := ind.ne_zero 1
  have of_equiv2 := B.of_equiv2 hγ (coordinate_form_admissible i) hd
  have par : MetricCone.Orthogonal2 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [MetricCone.Orthogonal2, inner_comm, B.gram_F_F_indep hγ hγ ind, B.gram_F_H_of_eq_zero hγ hγ (coordinate_form_admissible i) ne hd', add_zero]
  rw [box_comm, ← MetricCone.Orthogonal2.box_assoc2 of_equiv2 (MetricCone.Orthogonal2.box of_equiv2 (orthogonal_of_cancelled hγ hy' hd) par) (orthogonal_of_cancelled hγ hy hd),
    box_comm_of_cancelled hγ hy' hy ne, box_comm y' y, box_comm (B.F γ d),
    MetricCone.Orthogonal2.box_assoc2 of_equiv2 (orthogonal_of_cancelled hγ (B.isFibreClosedCone_cancelled.cone.box _ hy _ hy') hd) par]
end TransportedFamily

omit [Fact p.Prime] in
theorem agreeOff_rename {γ : RenamingGroup} {I J : Finset CoordSlot} (hγ : Renaming γ.1 I) (hd : Disjoint J I) {a b : SampleDomain}
    (h : agreeOff J a b) : agreeOff J (γ.1 a) (γ.1 b) := funext fun n => by
  by_cases hn : n.1 ∈ I
  · exact congrFun (hγ.2 a b (funext fun m => congrFun h ⟨m.1, Finset.disjoint_right.1 hd m.2⟩)) ⟨n.1, hn⟩
  · exact (congrFun (hγ.1 a) ⟨n.1, hn⟩).trans ((congrFun h n).trans (congrFun (hγ.1 b) ⟨n.1, hn⟩).symm)

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G) {u Φ : W.M.F}
omit h hG in
theorem HasTaggedMatrixLimit.outputNode (hΦ : HasTaggedMatrixLimit O u Φ) : InFixedPolar Φ := by
  obtain ⟨Ξ, stepLevel, R⟩ := exists_pairing_box_lower_bound W j 2
  have p₁ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) (energy_admissible (p := p) η l)
  have p₂ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η l) (isAdmissibleWeight.const (p := p) 0)
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  have controlled_approx_of_same_point : ControlledApprox Ξ Φ (targetDegree D η l j) := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.supported_on_of_depends_on (fixed_box_of_eqv (weighted_digit_sum_symmetric p₁).eqv (weighted_digit_sum_symmetric p₂).eqv g₀.exists_uniform_multiplier_of_lifts))).trans hΦ.controlled_approx_of_same_point
  simpa using controlled_approx_of_same_point.outputNode R.of_equiv2 ((flat_cancels_on_steps R.of_equiv2).box _ (R.cancels_weighted_digit_sum D p₁ two_pos) _ (R.cancels_weighted_digit_sum D p₂ one_lt_two))
    (inFixedPolar_box_of_symmetric (weighted_digit_sum_symmetric p₁) (weighted_digit_sum_symmetric p₂) g₀.exists_uniform_multiplier_of_lifts) R.inv 0

include h hG
theorem lowMap_generator_eq (g : LinearGroup p j) {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : O.T.b.toFiltration3 g (O.G' a) = O.G' (g.1 a) := by
  rw [O.T.transfer_equivariant, even_coordinate_action_apply, (symmetric_up h hG).eqv _ _ (nondegenerate_of_nonzero_reduction ha), rename_evenLinearForm]
theorem HasTaggedMatrixLimit.move (hΦ : HasTaggedMatrixLimit O u Φ) (g : LinearGroup p j) : rho2 _ evenEmbedding g • Φ ∈ routeSlots G g {0, 1} (upperThreshold η l) ∧
    O.inducedMap (rho2 _ evenEmbedding g • Φ) = limitPair O (survives g 0) (survives g 1) ∧ (pairExpansion g 0 1).On2 (rho2 _ evenEmbedding g • Φ) := by
  refine ⟨by simpa using routeSlots.move h hG hΦ.hAdmissible4 g, ?_, by simpa [SignedDigitExpansion.On2, pairExpansion] using hΦ.on⟩
  rw [GrowthActionCompatibility.inducedMap, ← even_coordinate_action_apply, ← O.T.transfer_equivariant, ← GrowthActionCompatibility.inducedMap, hΦ.inducedMap, limitPair, limitPair, ← lowMap_generator_eq h hG g (reduceCoeffs_basis_ne_zero 0),
    ← lowMap_generator_eq h hG g (reduceCoeffs_basis_ne_zero 1), ← O.act_filtration_step h hG (energy_admissible η l) g (reduceCoeffs_basis_ne_zero 0)]
  simp only [GroupAction2.toFiltration3, FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_smul]

theorem up_mem_growth_closure (O : GrowthActionCompatibility D η l G) (g : LinearGroup p j) (a : ℕ) : G.up (j + 1) (evenLinearForm (survives g a)) ∈ growthMatchingClosure G g :=
  mem_growth_closure_of_matches ((O.lift_up_zero h hG).single_coordinate_condition h hG g a)
theorem generator_quad_eq_graph (g : LinearGroup p j) (a b c d : ℕ) : (O.G' (survives g a) ⊞₂ O.G' (survives g b)) ⊞₂ (O.G' (survives g c) ⊞₂ O.G' (survives g d)) =
    O.inducedMap ((G.up (j + 1) (evenLinearForm (survives g a)) ⊞₂ G.up (j + 1) (evenLinearForm (survives g b))) ⊞₂
      (G.up (j + 1) (evenLinearForm (survives g c)) ⊞₂ G.up (j + 1) (evenLinearForm (survives g d)))) := by
  have mem := up_mem_growth_closure h hG O g
  have cone := (isSubcone_and_isClosed h hG g).1
  rw [GrowthActionCompatibility.inducedMap, (map_preserves_cone_geometry h hG O.T (cone.box _ (mem a) _ (mem b)) (cone.box _ (mem c) _ (mem d))).2.1,
    (map_preserves_cone_geometry h hG O.T (mem a) (mem b)).2.1, (map_preserves_cone_geometry h hG O.T (mem c) (mem d)).2.1]

theorem limitPair_shear_box_eq (i : ℕ) :
    limitPair O (basisVector 0 + basisVector (2 * i + 2)) (basisVector 1 + basisVector (2 * i + 3)) ⊞₂ limitPair O (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) =
      limitPair O (basisVector 0) (basisVector 1) ⊞₂ limitPair O (basisVector (2 * i + 2)) (basisVector (2 * i + 3)) := by
  have hψ := energy_admissible (p := p) η l
  obtain ⟨b₀, b₁, b₂⟩ := survives_shearFromBase (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have admissibleMultiplicityFamilies : ∀ {a b : LevelVector p j}, reduceCoeffs a ≠ 0 → reduceCoeffs b ≠ 0 → O.Z.isCancelledAll (upperThreshold η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.isFibreClosedCone_cancelled.cone.smul _ _ (cancelled_generator_pair O h hG ha hb)
  have ind := generator_forms_independent (shearFromBase p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have hReducedBasisIndependent : LinearIndependent (ZMod p) ![reduceCoeffs (basisVector 0 : LevelVector p j), reduceCoeffs (basisVector (2 * i + 2) : LevelVector p j)] :=
    generator_forms_independent 1 (by omega)
  have V := generator_quad_eq_graph (O := O) h hG (shearFromBase p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := generator_quad_eq_graph (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.up_properties h j.le_succ).2.1
  have e := le_vectorTimesRow (symmetric_up h hG) (symmetric_up h hG) (symmetric_up h hG).eqv (symmetric_up h hG).eqv flat flat _ _
    ((generalPosition_pair zero_ne_one).pair2 (generalPosition_pair (a := 2 * i + 2) (b := 2 * i + 3) (by omega)) (disjoint_pairIndexSet (by omega))).exists_uniform_multiplier_of_lifts
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, evenLinearForm, evenLinearForm, linear_form_add, linear_form_add] at V
  rw [limitPair, limitPair, limitPair, box_interchange_of_cancelled hψ (admissibleMultiplicityFamilies (b₀ ▸ reduce_basis_image_ne_zero _ 0) (b₁ ▸ reduce_basis_image_ne_zero _ 1))
      (admissibleMultiplicityFamilies (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) ind (i := 0) (by simp [reduce_coeffs_add, reduce_coeffs_basis]) (by simp [reduce_coeffs_basis]),
    box_interchange_of_cancelled hψ (admissibleMultiplicityFamilies (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) (admissibleMultiplicityFamilies (reduceCoeffs_basis_ne_zero _) (reduceCoeffs_basis_ne_zero _)) hReducedBasisIndependent (i := 0)
      (by simp [reduce_coeffs_basis]) (by simp [reduce_coeffs_basis]), reduce_coeffs_add, O.Z.F_add_box_eq hψ hReducedBasisIndependent, ← smul_box, ← smul_box, V]
  exact congrArg₂ (fun x y => upperThreshold η l • x ⊞₂ y) ((congrArg O.inducedMap e).trans V'.symm) rfl

theorem HasTaggedMatrixLimit.flat (hΦ : HasTaggedMatrixLimit O u Φ) (i : ℕ) : rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ ⊞₂ rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ =
    Φ ⊞₂ rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := survives_shearToBase (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := survives_shearFromBase (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := survives_swapBaseWithPair (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : survives (shearToBase p j i * swapBaseWithPair p j i) 0 = basisVector 0 + basisVector (2 * i + 2) := by rw [survives_mul, c₀, ← a₀]
  have e₁ : survives (shearToBase p j i * swapBaseWithPair p j i) 1 = basisVector 1 + basisVector (2 * i + 3) := by rw [survives_mul, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (shearToBase p j i * swapBaseWithPair p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (swapBaseWithPair p j i)
  have hIndexPairsDisjoint : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := routeSlots.toFamily2 h hG (subFamily_pair_eq_of_survives (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := routeSlots.toFamily2 h hG (subFamily_pair_eq_of_survives (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have hPairAtM := routeSlots.toFamily2 h hG (subFamily_pair_eq_of_survives (g' := 1) c₀ c₁) m₂
  have sp : SubFamily (shearFromBase p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) = SubFamily 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => survives_mem_subFamily (1 : LinearGroup p j) hl
    have hUnionIndex := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => survives_mem_subFamily (shearFromBase p j i) hl
    refine subFamily_eq_of_mutual_mem ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and, forall_eq] at one hUnionIndex ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at hUnionIndex
      exact ⟨⟨(Submodule.add_mem_iff_left _ hUnionIndex.2.1).1 hUnionIndex.1.1,
        (Submodule.add_mem_iff_left _ hUnionIndex.2.2).1 hUnionIndex.1.2⟩, hUnionIndex.2⟩
  rw [← dist_eq_zero, ← (map_preserves_cone_geometry h hG O.T (routeSlots.mem_growth_matching_closure (routeSlots.toFamily2 h hG sp (routeSlots.box h hG hIndexPairsDisjoint m₃ m₄)))
      (routeSlots.mem_growth_matching_closure (routeSlots.box h hG hIndexPairsDisjoint hΦ.hAdmissible4 hPairAtM))).1, (map_preserves_cone_geometry h hG O.T (routeSlots.mem_growth_matching_closure m₃) (routeSlots.mem_growth_matching_closure m₄)).2.1,
    (map_preserves_cone_geometry h hG O.T (routeSlots.mem_growth_matching_closure hΦ.hAdmissible4) (routeSlots.mem_growth_matching_closure hPairAtM)).2.1, dist_eq_zero]
  change O.inducedMap _ ⊞₂ O.inducedMap _ = O.inducedMap _ ⊞₂ O.inducedMap _
  rw [g₁, g₂, hΦ.inducedMap, e₀, e₁, c₀, c₁, limitPair_shear_box_eq h hG]

theorem HasTaggedMatrixLimit.perm_apply_eq_of_fixes_torsion (hΦ : HasTaggedMatrixLimit O u Φ) : Invariant2 (inputVar p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, hFromIndex⟩ := exists_doubling_element (p := p) (j := j) I
  replace hFromIndex := hFromIndex i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := survives_shearToBase (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := survives_swapBaseWithPair (p := p) (j := j) i
  have hAdjacentPair := generalPosition_pair (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : SampleDomain → Γ}, rename2 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.rename_eq_of_disjoint hI hFromIndex.symm hAdjacentPair.dependsOn)
  have hTripleAtG := pairExpansion_agree_off (g := swapBaseWithPair p j i) (by omega) c₂ c₃ c₄
  have cov' := pairExpansion_agree_off (g := shearToBase p j i * swapBaseWithPair p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [survives_mul, c₂]; exact a₂ 0 (by omega) (by omega)) (by rw [survives_mul, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [survives_mul, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := pairExpansion_is (swapBaseWithPair p j i) zero_ne_one
  have is' := pairExpansion_is (shearToBase p j i * swapBaseWithPair p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [survives_mul, survives_mul, c₀, c₁, ← survives, ← survives, a₀, a₁, evenLinearForm, evenLinearForm, linear_form_add, linear_form_add] at is'
  have on : SupportedOn (pairIndexSet p j (2 * i + 2) (2 * i + 3)) (rho2 _ evenEmbedding (swapBaseWithPair p j i) • Φ) :=
    copySupport_on_iff.1 ((SignedDigitExpansion.on_iff_of_relations_eq (is.symm.trans hAdjacentPair.is) hTripleAtG _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ = rho2 _ evenEmbedding (shearToBase p j i * swapBaseWithPair p j i) • Φ :=
    smul_eq_of_on (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ agreeOff_rename hI hFromIndex (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [smul_box2] at e
  rw [fixed, on γ I hI hFromIndex, hΦ.flat h hG i] at e
  have off := hΦ.on.agreeOff (W := W) (disjoint_pairIndexSet (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (dist_box_and_assoc_of_adapted (hΦ.outputNode.g _) (copySupport_on_iff.2 on) (copySupport_adapted_iff.2 (off.g hI hFromIndex)) (copySupport_adapted_iff.2 off)).1,
    box_comm, ← e, box_comm, dist_self]

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
