/- Reading edition
Establish the translation identity for a tagged matrix limit. Split it into a
scaled copy and a stabilizer projection, then use that projection to lift the
restricted tent weight.
-/

import P.Arithmetic.C.CutOutWeightTaggedLimit

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Admissible9.LocalConstruction
open AuxiliaryTheory MetricCone CompleteCATZeroSpace PrimeCoordinates PrimeCoordinates.DigitPartitions
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {η l η' l' : ℝ} {D : WeightedSupportSystem W} {G : LevelFunction W j}
variable [K : MeasurableCutSet]

variable [W.IsDense] {O : GrowthActionCompatibility D η l G} (h : PrimeCoordinates.WindowParams p η l) (hG : Good D η l j G)
  {u Φ : W.M.F}
include h hG
theorem HasTaggedMatrixLimit.swap_tagged_limit_box (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : Φ ⊞₂ upperThreshold η' l' • G.up (j + 1) (inputCoord p j 2) =
    rho2 _ evenEmbedding (swapBasis p j 1 2) • Φ ⊞₂ upperThreshold η' l' • G.up (j + 1) (inputCoord p j 1) := by
  have s₀ : basisImage (swapBasis p j 1 2) 0 = basisVector 0 := swapNodes_basis 1 2 0
  have s₁ : basisImage (swapBasis p j 1 2) 1 = basisVector 2 := swapNodes_basis 1 2 1
  obtain ⟨m, inducedMap, -⟩ := hΦ.move h hG (swapBasis p j 1 2)
  have m' := closedLevelSet.mem_growth_matching_closure (closedLevelSet.toFamily2 h hG (subFamily_pair_eq_of_basisImage (g' := 1) s₀ s₁) m)
  have cone := (isSubcone_and_isClosed h hG (1 : LinearGroup p j)).1
  have mG := fun a => cone.smul (upperThreshold η' l') _ (up_mem_growth_closure h hG O 1 a)
  have hScaledMemCone := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero a))
  have hConeSmul := fun a b => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _
      (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero a) (reduceCoeffs_basis_ne_zero b))
  have V : ∀ a b c, (O.G' (basisVector a) ⊞₂ O.G' (basisVector b)) ⊞₂ O.G' (basisVector c) =
      O.inducedMap ((G.up (j + 1) (inputCoord p j a) ⊞₂ G.up (j + 1) (inputCoord p j b)) ⊞₂ G.up (j + 1) (inputCoord p j c)) :=
          fun a b c => by
    have mem := up_mem_growth_closure h hG O 1
    exact ((map_preserves_cone_geometry h hG O.T (cone.box _ (mem a) _ (mem b)) (mem c)).2.1.trans
      (congrArg (· ⊞₂ _) (map_preserves_cone_geometry h hG O.T (mem a) (mem b)).2.1)).symm
  obtain ⟨u₀, u₁₂, ind⟩ := uniform_pair_iff.1
      (nondegenerate_input_and_two.comp (uniform_fibers_equiv (Equiv.prodAssoc _ _ _)) :
    Uniform2 (pair2 (inputCoord p j 0) (digitCoordPair p j 1 2)))
  have assoc := fun {y y'} => fun hy hy' =>
    (dist_box_and_assoc_of_indep ind (y := y) (y' := y') ((symmetric_up h hG).inFixedPolar _ u₀)
        ((symmetric_up h hG).eqv.invariant_of_uniform u₀) hy hy').2
  have f₁ := ((symmetric_up h hG).eqv.invariant_of_uniform (generalPosition_inputCoord 1).uniform).mono (fst_factors_through_pair _ (inputCoord p j 2))
  have f₂ := ((symmetric_up h hG).eqv.invariant_of_uniform (generalPosition_inputCoord 2).uniform).mono (snd_factors_through_pair (inputCoord p j 1) _)
  refine dist_eq_zero.1 ((map_preserves_cone_geometry h hG O.T (cone.box _ (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) _ (mG 2))
    (cone.box _ m' _ (mG 1))).1.symm.trans ?_)
  rw [(map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) (mG 2)).2.1, (map_preserves_cone_geometry h hG O.T m' (mG 1)).2.1, O.T.transfer_smul2,
      O.T.transfer_smul2,
    dist_eq_zero]
  change O.inducedMap _ ⊞₂ _ • O.G' (basisVector 2) = O.inducedMap _ ⊞₂ _ • O.G' (basisVector 1)
  rw [hΦ.inducedMap, inducedMap, s₀, s₁, limitPair, limitPair, box_comm_of_cancelled (restrictedTentWeight_admissible η' l') (hConeSmul 0 1) (hScaledMemCone 2) (reduceCoeffs_basis_ne_zero 0),
    box_comm_of_cancelled (restrictedTentWeight_admissible η' l') (hConeSmul 0 2) (hScaledMemCone 1) (reduceCoeffs_basis_ne_zero 0), ← smul_box, ← smul_box, V, V,
        ← assoc f₁ f₂,
    ← assoc f₂ f₁, box_comm (G.up _ (inputCoord p j 1))]

theorem HasTaggedMatrixLimit.split (hΦ : HasTaggedMatrixLimit O η' l' u Φ) : Φ =
    upperThreshold η' l' • G.up (j + 1) (inputCoord p j 1) ⊞₂ stabilizerProj (inputCoord p j 0) Φ := by
  have fix := hΦ.perm_apply_eq_of_fixes_torsion h hG
  have hThreshold3 := symmetric_smul (symmetric_up h hG) (upperThreshold η' l')
  have t₀ : rename2 (rho2 _ evenEmbedding (swapBasis p j 1 2)) (inputCoord p j 0) = inputCoord p j 0 :=
      (rename_evenLinearForm _ _).trans (congrArg evenLinearForm (swapNodes_basis 1 2 0))
  have t₁ : rename2 (rho2 _ evenEmbedding (swapBasis p j 1 2)) (inputCoord p j 1) = inputCoord p j 2 :=
      (rename_evenLinearForm _ _).trans (congrArg evenLinearForm (swapNodes_basis 1 2 1))
  have fix' : Invariant2 (digitCoordPair p j 0 2) (rho2 _ evenEmbedding (swapBasis p j 1 2) • Φ) := by
    rw [digitCoordPair, ← t₀, ← t₁]
    exact fix.smul _
  have e := congrArg (stabilizerProj (digitCoordPair p j 0 1)) (hΦ.swap_tagged_limit_box h hG)
  have cone := stabilizer_fixed_closed_subcone (X := W.M.F) (digitCoordPair p j 0 1)
  rw [box_comm, box_comm (_ • Φ), proj_box_eq_of_indep (uniform_pair_iff.1 nondegenerate_input_and_two).2.2.symm
      (fun _ _ e => e)
      (hThreshold3.inFixedPolar _ (generalPosition_inputCoord 2).uniform) (hThreshold3.eqv.invariant_of_uniform (generalPosition_inputCoord 2).uniform) fix, stabilizerProj,
          proj_eq_self (cone.1.closed_convex_nonempty cone.2) fix,
    stabilizer_proj_eq_of_mutual_dep (Z := digitCoordPair p j 0 1) (Z' := digitCoordPair p j 1 0) (determined_comp _ Prod.swap)
        (determined_comp _ Prod.swap),
    pair_proj_box_of_indep (uniform_pair_iff.1 (nondegenerate_reassociate nondegenerate_input_and_two)).2.2 (fst_factors_through_pair _ _)
        (hThreshold3.inFixedPolar _ (generalPosition_inputCoord 1).uniform)
      (hThreshold3.eqv.invariant_of_uniform (generalPosition_inputCoord 1).uniform) fix'] at e
  have keep := smul_stabilizer_proj (rho2 _ evenEmbedding (swapBasis p j 1 2)) (inputCoord p j 0) Φ
  have f₀ : Invariant2 (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ) := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  rw [t₀, f₀ _ t₀] at keep
  rwa [← keep] at e

theorem HasTaggedMatrixLimit.lift (hΦ : HasTaggedMatrixLimit O η' l' u Φ) (h' : PrimeCoordinates.WindowParams p η' l') {a a' : ℝ → ℝ≥0}
    (hu : SaturatedFiltration O (branchWeightThreshold p l') a a' u) :
    O.Lift (upperThreshold η' l') (restrictedTentWeight η' l') (orbitExtension (inputCoord p j 0) (stabilizerProj (inputCoord p j 0) Φ)) := by
  have split := hΦ.split h hG
  set q₀ := stabilizerProj (inputCoord p j 0) Φ
  have hψ := restrictedTentWeight_admissible (p := p) η' l'
  have g₀ := generalPosition_pair (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := uniform_pair_iff.1 g₀.uniform
  have f₀ : Invariant2 (inputCoord p j 0) q₀ := (subcone_projection_estimates (stabilizer_fixed_closed_subcone _).1 (stabilizer_fixed_closed_subcone _).2 Φ).1
  obtain ⟨eqv, hEquivSpec⟩ := orbit_extension_eqv_and_base u₀ f₀
  set q := orbitExtension (inputCoord p j 0) q₀
  have hThreshold3 := symmetric_smul (symmetric_up h hG) (upperThreshold η' l')
  have n₀ : InFixedPolar q₀ := by
    rw [fixed_polar_iff_fixed_proj_eq_zero, ← (invariantPart_and_polar_box_of_indep ind.symm (hThreshold3.inFixedPolar _ u₁) (hThreshold3.eqv.invariant_of_uniform u₁) f₀).1, ← split, ← fixed_polar_iff_fixed_proj_eq_zero]
    exact hΦ.outputNode
  have hQEquivariant : EquivariantPolarFamily q := ⟨eqv, fun L hL => by
    obtain ⟨g, rfl⟩ := PrimeCoordinates.DigitPartitions.exists_renaming_of_uniform u₀ hL
    rw [← eqv g _ u₀, hEquivSpec]
    exact n₀.g g⟩
  have hInputEstimate := O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero (p := p) (j := j) 0)
  have hGramG : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = upperThreshold η' l' * (j * windowLogWidth η) := fun L hL => by
    obtain ⟨g, rfl⟩ := PrimeCoordinates.DigitPartitions.exists_renaming_of_uniform u₀ hL
    rw [← eqv g _ u₀, ← (symmetric_up h hG).eqv g _ u₀, inner_smul_smul2, hEquivSpec,
      ← gram_box_indep ind.symm (hThreshold3.inFixedPolar _ u₁) (hThreshold3.eqv.invariant_of_uniform u₁) f₀ ((symmetric_up h hG).eqv.invariant_of_uniform u₀), ← split]
    refine (map_preserves_cone_geometry h hG O.T (closedLevelSet.mem_growth_matching_closure hΦ.hRouteSlots) (up_mem_growth_closure h hG O 1 0)).2.2.symm.trans ?_
    have hOpposite := O.Z.opposite_of_admissible_form hψ (coordinate_form_admissible 0) (d := reduceCoeffs (basisVector 0 : LevelVector p j)) (by simp [reduce_coeffs_basis])
    change pairing2 (O.inducedMap Φ) (O.G' (basisVector 0)) = _
    rw [hΦ.inducedMap, limitPair, inner_comm, MetricCone.PairingSumZero.inner_box_right_of_pairingSumZero hOpposite
        (orthogonal_of_cancelled hψ (O.Z.isFibreClosedCone_cancelled.cone.smul _ _
            (cancelled_generator_pair O h hG (reduceCoeffs_basis_ne_zero 0) (reduceCoeffs_basis_ne_zero 1)))
          (by simp [reduce_coeffs_basis])) (orthogonal_of_cancelled hψ hInputEstimate (by simp [reduce_coeffs_basis])),
              (hInputEstimate.pairings_eq_zero_and_cancels hψ).1 _ (reduceCoeffs_basis_ne_zero 0),
      inner_smul_right2, box_comm, gram_box_self_right, norm_graph_map, norm_up_sq h hG u₀,
      show pairing2 (O.G' (basisVector 0)) (O.G' (basisVector 1)) = _ from
          (map_preserves_cone_geometry h hG O.T (up_mem_growth_closure h hG O 1 0) (up_mem_growth_closure h hG O 1 1)).2.2]
    simp [show pairing2 (G.up (j + 1) (evenLinearForm (basisImage 1 0))) (G.up (j + 1) (evenLinearForm (basisImage 1 1))) =
        0 from gram_up_eq_zero_of_nondegenerate h hG g₀.uniform]
  have le : Le q fun E => upperThreshold η' l' • partitionValue W E := by
    obtain ⟨τ, t₀, t₁, t₂, fixed⟩ := hu.shift
    obtain ⟨-, hInputNondegenerate, i₂⟩ := uniform_pair_iff.1 (nondegenerate_input_and_two (p := p) (j := j))
    have plus : FixedByFiniteCoordStabilizer (branchWeightThreshold p l' • partitionValue W (inputCoord p j 2) ⊞₂ u) :=
        Invariant2.fixed_by_finite_coord_stabilizer (Z := pair2 (digitCoordPair p j 0 1) (inputCoord p j 2))
      ((stabilizer_fixed_closed_subcone _).1.box _ (((stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)) _
        (hu.fix.mono (fst_factors_through_pair _ _))) nondegenerate_input_and_two.1
    have e := smul_weight_cut τ plus (doubleLowerThreshold η' l')
    rw [fixed, weight_cut_scaled_partition_box hInputNondegenerate i₂.symm hu.fix (threePointTotalThreshold_eq_upper_add_lower h' ▸ le_add_self), threePointTotalThreshold_eq_upper_add_lower h',
        add_tsub_cancel_right,
      hΦ.cut (hΦ.perm_apply_eq_of_fixes_torsion h hG), split, ← hEquivSpec, smul_box2, smul_box2, smul_comm, smul_comm τ, smul_partitionElement τ hInputNondegenerate.1,
          eqv τ _ u₀,
      (symmetric_up h hG).eqv τ _ u₁, t₀, t₁, t₂, box_comm, box_comm (_ • partitionValue W _)] at e
    have u₃ : Uniform2 (pair2 (pair2 (inputCoord p j 1) fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) (inputCoord p j 2)) :=
      nondegenerate_comp_bijective nondegenerate_input_and_two (f := fun x => ((x.1.2, x.1.1 + x.2), x.2))
          (Function.bijective_iff_has_inverse.2
        ⟨fun x => ((x.1.2 - x.2, x.1.1), x.2), fun _ => by simp, fun _ => by simp⟩)
    have hPairComponent := (uniform_pair_iff.1 (uniform_pair_iff.1 u₃).1).2.1
    have sh := box_shift_absorb hThreshold3.eqv ((hG.up_properties h j.le_succ).2.2.1.smul (upperThreshold η' l')) u₃
        (hQEquivariant.inFixedPolar _ hPairComponent) (eqv.invariant_of_uniform hPairComponent)
    obtain ⟨-, hSwappedComponent, i₁⟩ := uniform_pair_iff.1 (nondegenerate_reassociate (nondegenerate_input_and_two (p := p) (j := j)))
    have hScaledFixed : Invariant2 (digitCoordPair p j 0 2) (upperThreshold η' l' • partitionValue W (inputCoord p j 2)) :=
      ((stabilizer_fixed_closed_subcone _).1.smul _ _ (partitionElement_fixedByStabilizer hInputNondegenerate.1)).mono (snd_factors_through_pair _ _)
    have hQInputFixed : Invariant2 (digitCoordPair p j 0 2) (q (inputCoord p j 0)) := (eqv.invariant_of_uniform u₀).mono (fst_factors_through_pair _ _)
    have hQSumFixed : Invariant2 (digitCoordPair p j 0 2) (q fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) :=
      (eqv.invariant_of_uniform hPairComponent).mono (determined_comp (digitCoordPair p j 0 2) fun x => x.1 + x.2)
    have cancel := fun {y y'} => fun hy hy' =>
        dist_box_and_assoc_of_indep i₁ (y := y) (y' := y') (hThreshold3.inFixedPolar _ u₁) (hThreshold3.eqv.invariant_of_uniform u₁) hy hy'
    have base : (q fun ω => inputCoord p j 0 ω + inputCoord p j 2 ω) ⊞₂ upperThreshold η' l' • partitionValue W (inputCoord p j 2) =
        q (inputCoord p j 0) ⊞₂ upperThreshold η' l' • partitionValue W (inputCoord p j 2) := by
      rw [← dist_eq_zero, ← (cancel ((stabilizer_fixed_closed_subcone _).1.box _ hQSumFixed _ hScaledFixed)
          ((stabilizer_fixed_closed_subcone _).1.box _ hQInputFixed _ hScaledFixed)).1,
        (cancel hQSumFixed hScaledFixed).2, (cancel hQInputFixed hScaledFixed).2, ← e, dist_eq_zero, box_comm _ (q _), box_comm _ (q _)]
      exact sh.symm
    intro E E' hE
    obtain ⟨g, hg⟩ := PrimeCoordinates.DigitPartitions.exists_renaming_of_uniform hSwappedComponent hE
    obtain rfl : rename2 g (inputCoord p j 0) = E := funext fun ω => congrArg Prod.fst (congrFun hg ω)
    obtain rfl : rename2 g (inputCoord p j 2) = E' := funext fun ω => congrArg Prod.snd (congrFun hg ω)
    have := congrArg (g • ·) base
    simp only [smul_box2] at this
    rwa [eqv g _ hPairComponent, eqv g _ u₀, smul_comm, smul_partitionElement g hInputNondegenerate.1] at this
  refine ⟨hψ, hQEquivariant, le, hGramG, ?_, fun L hL => ?_⟩
  · have hQZeroMem : q₀ ∈ growthMatchingClosure G 1 := hEquivSpec ▸ mem_growth_closure_of_matches (eventualEquality_single_weight h hG 1 0 eqv le hGramG)
    have mG := (isSubcone_and_isClosed h hG (1 : LinearGroup p j)).1.smul (upperThreshold η' l') _ (up_mem_growth_closure h hG O 1 1)
    have e : O.inducedMap Φ = upperThreshold η' l' • O.G' (basisVector 1) ⊞₂ O.inducedMap q₀ := by
      rw [← O.T.transfer_smul2, split]
      exact (map_preserves_cone_geometry h hG O.T mG hQZeroMem).2.1
    obtain ⟨hOpposite, hEquivAux⟩ := O.adapted_growth_cancellation_and_gram h hG 1 1
    have off : ∀ {y : W.M.F}, Invariant2 (inputCoord p j 0) y → (coordinateExpansion evenEmbedding (1 : LinearGroup p j) 1).IsAdapted W y := fun hy => by
      rw [coordinateExpansion, map_one]
      exact copySupport_adapted_iff.2 (((generalPosition_inputCoord 0).supported_on_of_depends_on hy).stepsDisjointGenerated (by simp [evenPairIndex_inj]))
    have par := fun {y} hy => (orthogonal_of_opposite_cancels_on_steps (x := y) hOpposite hy).smul_left2 (upperThreshold η' l')
    have k₀ := (isBoxCone_cancels_on_steps hOpposite).smul (upperThreshold η' l') _ (hEquivAux _ (off ((symmetric_up h hG).eqv.invariant_of_uniform u₀))).1
    have k₁ := (O.lowElement_cancels_and_orthogonal h hG hψ 1 1 (reduceCoeffs_basis_ne_zero (j := j) 0)).1
    have hScaledMemCone := fun a => O.Z.isFibreClosedCone_cancelled.cone.smul (upperThreshold η' l') _ (O.cancelled_growth_of_reduce_ne_zero h hG (reduceCoeffs_basis_ne_zero a))
    rw [hΦ.inducedMap, limitPair, smul_box, ← box_comm_of_cancelled hψ (hScaledMemCone 0) (hScaledMemCone 1) (reduceCoeffs_basis_ne_zero 0),
        box_comm _ (O.inducedMap q₀)] at e
    rw [hEquivSpec, ← reduce_coeffs_basis (j := j), ← dist_eq_zero, ← MetricCone.PairingSumZero.dist_box_right_eq_of_orthogonal (smul_box_eq_zero hOpposite (upperThreshold η' l'))
      (par (hEquivAux _ (off f₀)).1) (par ((isBoxCone_cancels_on_steps hOpposite).box _ k₀ _ k₁)), dist_eq_zero]
    exact e.symm
  · obtain ⟨g, rfl⟩ := PrimeCoordinates.DigitPartitions.exists_renaming_of_uniform u₀ hL
    have p₁ := weighted_digit_sum_symmetric (D := D) (j := j + 1)
        (transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') hψ)
    have p₂ := transition_weights_admissible (η := η) (l := l) (j := j) (ϱ := upperThreshold η' l') (isAdmissibleWeight.const (p := p) 0)
    rw [← eqv g _ u₀, ← prefix_partition_sum_equivariant _ g _ u₀, transitionDigitSum, ← p₁.eqv g _ u₀, hEquivSpec]
    refine controlledApprox_rename g (le_antisymm (le_trans (asymptoticDist_le_of_dist_le fun t => ?_) hΦ.controlled_approx_of_same_point.le) (asymptotic_dist_nonneg _ _ _))
    have hp : 3 ≤ p := by linarith [h.seven_le_p]
    have x₀ := (stabilizer_fixed_closed_subcone _).1.smul t _ (inFixedPolar_and_fixed_prefix (W := W) u₀).2
    have x₁ := (stabilizer_fixed_closed_subcone _).1.smul t _ (inFixedPolar_and_fixed_prefix (W := W) u₁).2
    have pr : ∀ {x y : W.M.F}, InFixedPolar x → Invariant2 (inputCoord p j 1) x → InFixedPolar (x ⊞₂ t • prefixPartitionSum W (j + 1) (inputCoord p j 1)) →
        Invariant2 (inputCoord p j 0) y →
        stabilizerProj (inputCoord p j 0) ((x ⊞₂ y) ⊞₂ t • basePairPrefixSum W j) = y ⊞₂ t • prefixPartitionSum W (j + 1) (inputCoord p j 0) :=
                fun hxPolar fx hNormSq hFixedMem => by
      have hBox := (stabilizer_fixed_closed_subcone _).1.box _ hFixedMem _ x₀
      rw [basePairPrefixSum, box_comm (prefixPartitionSum W _ _), smul_box,
        (indep_product_formulas ind.symm hxPolar ((inFixedPolar_and_fixed_prefix u₁).1.smul t) hNormSq fx x₁ hFixedMem x₀).2.2,
        proj_box_eq_of_indep ind.symm (fun _ _ e => e) hNormSq ((stabilizer_fixed_closed_subcone _).1.box _ fx _ x₁) hBox, stabilizerProj,
        proj_eq_self ((stabilizer_fixed_closed_subcone _).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2) hBox]
    have hSamePointApprox := ((O.lift_up_zero h hG).smul h hG (upperThreshold η' l')).controlled_approx _ u₁
    rw [← pr (hThreshold3.inFixedPolar _ u₁) (hThreshold3.eqv.invariant_of_uniform u₁)
        ((hSamePointApprox.inFixedPolar_and_hasGaussianMoments u₁ hp (transition_weights_admissible ((isAdmissibleWeight.const 0).smul _))).1 t) f₀,
      ← pr ((weighted_digit_sum_symmetric p₂).inFixedPolar _ u₁) ((weighted_digit_sum_symmetric (D := D) p₂).eqv.invariant_of_uniform u₁)
        (((controlled_refl _ _).inFixedPolar_and_hasGaussianMoments u₁ hp p₂).1 t) (p₁.eqv.invariant_of_uniform u₀), ← split,
            box_comm (weightedDigitConeSum D _ _ (inputCoord p j 1))]
    exact ((lipschitz_proj ((stabilizer_fixed_closed_subcone (inputCoord p j 0)).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone _).2)).dist_le_mul _ _).trans_eq
        (one_mul _)

end ArithmeticCore.E.Admissible9.LocalConstruction
