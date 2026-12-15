/- Reading edition
Shows how auxiliary coordinates determine successive factorization data and establishes
disjoint support of each gathered U term from B and its augmented tail.
-/

module
public import P.Zeta.G.GatheredUTails
public import P.Zeta.S.StabilizerFixedSetPairRelation
public import P.Zeta.C.CascadeFrameNondegeneracy
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.Auxiliary.P.PartitionEntropyAndWeightedPathCopies
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : ZeroDensityData2 L}

section PartitionTheory

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D]

theorem initial_x_determined_by_aux_v (X : Construction3 S D) : determinedBy (X.X 0) (pair2 X.baseCoord7 X.V) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  funext c
  simp [Construction3.X, Construction3.baseVal3, Construction3.T, h.1, h.2]

theorem t_and_offset_eq_of_aux_v_a_eq (X : Construction3 S D) {ω ω' : SampleDomain} (hU10 : X.baseCoord7 ω = X.baseCoord7 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.baseVal3 j ω = X.baseVal3 j ω' := by
  have hCoordsEq : ∀ j, X.baseVal3 j ω = X.baseVal3 j ω' := by
    intro j
    funext c
    simp only [Construction3.baseVal3, hV, hA]
  intro j
  refine ⟨?_, hCoordsEq j⟩
  induction j with
  | zero =>
    funext c
    simp only [Construction3.T, hU10]
  | succ j ih =>
    funext c
    simp only [Construction3.T, ih, hCoordsEq j]

theorem x_prime_eq_of_aux_v_a_eq (X : Construction3 S D) {ω ω' : SampleDomain} (hU10 : X.baseCoord7 ω = X.baseCoord7 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨hFirstAtJ, ha0⟩ := t_and_offset_eq_of_aux_v_a_eq X hU10 hV hA j
  obtain ⟨hFirstAtSucc, hAAtSucc⟩ := t_and_offset_eq_of_aux_v_a_eq X hU10 hV hA (j + 1)
  funext c
  simp only [Construction3.X', Construction3.X, hFirstAtJ, ha0, hFirstAtSucc, hAAtSucc]

end PartitionTheory

theorem pairwise_first_rows_independent (hH : Quantitative2.BandApproximantExists L) : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.DescentStepData,
    ∀ j < F.S.r, IsSeparatedSupport E.w.toExt {gatheredUTerm F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let jIndex : Fin F.S.r := ⟨j, hj⟩
  let T : SampleDomain → ResidueVector E.w.D F.S.sizeBound3 := fun ω => F.X.U ω jIndex
  let T' : SampleDomain → ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ jIndex} → ResidueVector E.w.D F.S.sizeBound3) :=
    fun ω => (F.X.baseCoord7 ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt jIndex (fun _ : Fin F.S.r => ResidueVector E.w.D F.S.sizeBound3)
  let e : (ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3)) ≃ (ResidueVector E.w.D F.S.sizeBound3 × (ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram ×
      ((i : Fin F.S.r) → ResidueVector E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ jIndex} → ResidueVector E.w.D F.S.sizeBound3))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : Uniform2 (pair2 T T') := Locality.nondegenerate_comp_equiv F.X.exists_uniform_multiplier_of_lifts e
  obtain ⟨-, hT', -⟩ := nondegenerate_pair_iff.1 hP
  have hU : Uniform2 F.X.U := by
    obtain ⟨-, hVNondeg, -⟩ := nondegenerate_pair_iff.1 (F.X.exists_uniform_multiplier_of_lifts : Uniform2 (pair2 F.X.baseCoord7 (pair2 F.X.V (pair2 F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := nondegenerate_pair_iff.1 hVNondeg
    exact (nondegenerate_pair_iff.1 hAU).2.1
  have hUNondeg : ∀ k (hk : k < F.S.r), Uniform2 fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (nondegenerate_family_iff.1 hU).1 ⟨k, hk⟩
  have hEdgeSpec : ∀ k, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e k) := fun k =>
    ⟨F.hOneLeM6.trans F.mLeN, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F k⟩
  have hcone := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → Invariant2 T' (gatheredUTerm F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have hURelation : determinedBy (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have hIndexNe : (⟨k, hk⟩ : Fin F.S.r) ≠ jIndex := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, hIndexNe⟩) h
      rw [gatheredUTerm, dif_pos hk]
      exact Invariant2.mono (E.ℛ.fix _ (hEdgeSpec k) F.hUpperAdmissible (hUNondeg k hk)) hURelation
    · rw [gatheredUTerm, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, determinedBy (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact x_prime_eq_of_aux_v_a_eq F.X h.1 h.2.1 h.2.2.1 i
  have hFixedSum : Invariant2 T' F.profileTower := by
    refine hcone.coneSum fun i _ => hcone.smul _ _ ?_
    exact Invariant2.mono (partitionElement_fixedByStabilizer (hT'.1.of_determined (hX' i))) (hX' i)
  have hFixedTail : Invariant2 T' (hTLeL F (j + 1)) := hcone.coneSum fun i _ => hoff _ (by omega)
  have hXZeroNondeg : Uniform2 (F.X.X 0) := by
    have h0 := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    have h1 := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 h0).2.1).1
    exact (nondegenerate_family_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hfB : determinedBy (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact initial_x_determined_by_aux_v F.X ω ω' (by simp only [pair2, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : Invariant2 T' F.B := Invariant2.mono (E.ℛ.fix (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hXZeroNondeg) hfB
  have hR : Invariant2 T (gatheredUTerm F j) := by
    rw [gatheredUTerm, dif_pos hj]
    exact E.ℛ.fix _ (hEdgeSpec j) F.hUpperAdmissible (hUNondeg j hj)
  refine ZetaTheory.ImportedHeightTransferSite.fixedByStabilizer_pair_relation hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ hFixedTail _ (hcone.smul _ _ hFixedSum)

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.BoundaryTerms

end
