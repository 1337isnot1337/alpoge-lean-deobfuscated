/- Reading edition
Establishes determination and nondegeneracy after isolating one auxiliary coordinate, then
shows that removing the weighted auxiliary partition sum leaves the Busemann evaluation
unchanged.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.A.AugmentedDescentBusemannEquality
public import P.Zeta.A.AdjacentStepProfileDifferenceBounds
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.Local2.ModularCascade Locality

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxiliarySumRemoval

theorem foldr_box_mem {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {𝒦 : Set X} (h : IsBoxCone 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (foldr_box_mem h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section Construction3

variable {S : ScaleConditions} {D : Type} [Fintype D] [DecidableEq D]

theorem trajectory_eq_of_digits_and_data_eq (X : Construction3 S D) {ω ω' : SampleDomain} (h0 : X.baseCoord7 ω = X.baseCoord7 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [Construction3.T, h0]
  | j + 1 => by
    have ih := trajectory_eq_of_digits_and_data_eq X h0 h1 h2 j
    have ha : X.baseVal3 j ω = X.baseVal3 j ω' := by funext c; simp [Construction3.baseVal3, h1, h2]
    funext c
    simp only [Construction3.T]
    rw [ih, ha]

theorem derived_copy_eq_of_base_eq (X : Construction3 S D) {ω ω' : SampleDomain} (h0 : X.baseCoord7 ω = X.baseCoord7 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.baseVal3 i ω = X.baseVal3 i ω' := by funext c; simp [Construction3.baseVal3, h1, h2]
    funext c
    simp only [Construction3.X]
    rw [ha, trajectory_eq_of_digits_and_data_eq X h0 h1 h2 i]
  funext c
  simp only [Construction3.X']
  rw [hX j, hX (j + 1)]

def combined_hypotheses (X : Construction3 S D) (k : Fin S.r) :=
  pair2 (pair2 X.baseCoord7 (pair2 X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem nondegenerate_aux_and_complement (X : Construction3 S D) (k : Fin S.r) : Uniform2 (pair2 (fun ω => X.U ω k) (combined_hypotheses X k)) := by
  have hU : Uniform2 (pair2 X.baseCoord7 (pair2 X.V (pair2 X.A X.U))) := X.exists_uniform_multiplier_of_lifts
  have key := DigitPartitions.nondegenerate_comp_bijective hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have hDEq : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [hDEq]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem other_aux_determined_by_complement (X : Construction3 S D) {j k : Fin S.r} (hj : j ≠ k) : determinedBy (fun ω => X.U ω j) (combined_hypotheses X k) := by
  intro ω ω' h
  simp only [combined_hypotheses, pair2, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem derived_copy_determined_by_complement (X : Construction3 S D) (k : Fin S.r) (j : ℕ) : determinedBy (X.X' j) (combined_hypotheses X k) := by
  intro ω ω' h
  simp only [combined_hypotheses, pair2, Prod.mk.injEq] at h
  exact derived_copy_eq_of_base_eq X h.1.1 h.1.2.1 h.1.2.2 j

theorem base_pair_determined_by_complement (X : Construction3 S D) (k : Fin S.r) : determinedBy (pair2 X.baseCoord7 X.V) (combined_hypotheses X k) := by
  intro ω ω' h
  simp only [combined_hypotheses, pair2, Prod.mk.injEq] at h
  simp only [pair2, h.1.1, h.1.2.1]

theorem aux_determined_by_aux_pair (X : Construction3 S D) (k : Fin S.r) : determinedBy (fun ω => X.U ω k) (pair2 X.A X.U) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  simp only [h.2]

end Construction3

variable {E : ZeroDensityData2 L}

theorem busemann_remove_aux_sum (F : E.DescentStepData) :
    E.S.b F.B (E.S.nu2 ((hU8 F ⊞₂ F.profileTower) ⊞₂ auxPartitionSum F)) = E.S.b F.B (E.S.nu2 (hU8 F ⊞₂ F.profileTower)) := by
  have hU : Uniform2 (pair2 F.X.baseCoord7 (pair2 F.X.V (pair2 F.X.A F.X.U))) := F.X.exists_uniform_multiplier_of_lifts
  obtain ⟨hXAuxNondeg, hRestNondeg, hXIndepRest⟩ := nondegenerate_pair_iff.1 hU
  obtain ⟨hV, hAU, hVIndepAU⟩ := nondegenerate_pair_iff.1 hRestNondeg
  obtain ⟨-, hUNondeg, -⟩ := nondegenerate_pair_iff.1 hAU
  have hXVIndepAU : AuxiliaryTheory.PrimeCoordinates.Indep (pair2 F.X.baseCoord7 F.X.V) (pair2 F.X.A F.X.U) := (Indep.box_assoc2 hXIndepRest hVIndepAU).1
  have hUCoordNondeg : ∀ j : Fin F.S.r, Uniform2 fun ω => F.X.U ω j :=
    ((nondegenerate_family_iff (E := fun j ω => F.X.U ω j)).1 hUNondeg).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (hUCoordNondeg j).1
  have hXAltLoc : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.of_determined ?_
    intro ω ω' h
    simp only [pair2, Prod.mk.injEq] at h
    exact derived_copy_eq_of_base_eq F.X h.1 h.2.1 h.2.2.1 j
  have hXZeroNondeg : Uniform2 (F.X.X 0) := by
    have h0 := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    have h1 := (nondegenerate_pair_iff.1 (nondegenerate_pair_iff.1 h0).2.1).1
    exact (nondegenerate_family_iff.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have hParams : ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hBN : InFixedPolar F.B := E.ℛ.outputNode (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hXZeroNondeg
  have hXVFixesB : Invariant2 (pair2 F.X.baseCoord7 F.X.V) F.B :=
    Invariant2.mono (E.ℛ.fix (F.X.X 0) hParams F.initialSizeParams.2.2.2.2 hXZeroNondeg) (DescentStepComparison.base_determinedBy_digits_pair F.X)
  have hExtSpec := Ext.polar_weighted_box E.w.toExt
  have hFixedPolarTangent : IsBoxCone {x : E.w.W.M.F | InFixedPolar x} := ⟨by
      have h0 := polar_partitionElement (W := E.w.W) (Loc.of_determined hXAuxNondeg.1 (Z' := fun _ : SampleDomain => ()) (fun _ _ _ => rfl))
      rwa [partitionElement_const] at h0, fun c x hx => hExtSpec.2.2 c x hx, fun x hx y hy => hExtSpec.2.1 x y hx hy⟩
  have hShiftChainEach : ∀ j : Fin F.S.r, ShiftChainCondition E.w E.sc E.depth6 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.hOneLeM6 F.mLeN, F.hMPrimeLeN, E.g, E.width_params_exist, E.hAdmit, Auxiliary28.AdjacentStep.profile_on_grid F j⟩
  have hTermsInFixedPolar : ∀ j : Fin F.S.r, InFixedPolar (E.ℛ.evalOrZero (F.e j) F.S.sizeBound3 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.outputNode _ (hShiftChainEach j) F.hUpperAdmissible (hUCoordNondeg j)
  have hUFixesTerms : ∀ j : Fin F.S.r, Invariant2 (fun ω => F.X.U ω j) (E.ℛ.evalOrZero (F.e j) F.S.sizeBound3 fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (hShiftChainEach j) F.hUpperAdmissible (hUCoordNondeg j)
  have hSumInFixedPolar : InFixedPolar (hU8 F ⊞₂ F.profileTower) :=
    hFixedPolarTangent.box _ (hFixedPolarTangent.smul _ _ (hFixedPolarTangent.coneSum fun j _ => hTermsInFixedPolar j)) _
      (hFixedPolarTangent.coneSum fun j _ => hFixedPolarTangent.smul _ _ (polar_partitionElement (hXAltLoc j)))
  have : E.w.W.IsDense := Ext.isDense E.w.toExt
  have hNodupListBound : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.nu2 ((hU8 F ⊞₂ F.profileTower) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • partitionValue E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.nu2 (hU8 F ⊞₂ F.profileTower)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, box_zero]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, DescentStepComparison.cone_zero_smul, zero_box]
        exact ih
      have hNondeg := nondegenerate_aux_and_complement F.X k
      obtain ⟨u', hu', hOpposite, hGradingAux, hKLe⟩ := ZetaTheory.ImportedHeightTransferSite.exists_grading_with_upperTails (h := E.w.toLocalExpansionData) hNondeg (F.σ k).toNNReal
      have hu : Quantitative2.InAdaptedPathRange E.w.toLocalExpansionData ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k) :=
        ⟨(PartitionPath.F (Setoid.ker fun ω => F.X.U ω k)).scale_transfer_props (F.σ k).toNNReal,
          chainClosure_reachable.scale (partitionPath_isAdapted (hUCoordNondeg k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (partitionPath_isAdapted (hUCoordNondeg k).1)⟩
      have hStepSetAux := (stabilizer_fixed_closed_subcone (X := E.w.W.M.F) (combined_hypotheses F.X k)).1
      have hK : IsBoxCone {y : E.w.W.M.F | Filtration2.CancelsOnSteps ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨hKLe 0 hFixedPolarTangent.zero hStepSetAux.zero, fun c x hx => hOpposite.compatible_smul hx c,
          fun x hx y hy => hOpposite.compatible_box hx hy⟩
      have hSumCancelsOnSteps : Filtration2.CancelsOnSteps ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k) u' (hU8 F ⊞₂ F.profileTower) := by
        refine hK.box _ (hK.smul _ _ (hK.coneSum fun j _ => ?_)) _ (hK.coneSum fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact hGradingAux _ (hUFixesTerms k)
          · exact hKLe _ (hTermsInFixedPolar j) (Invariant2.mono (hUFixesTerms j) (other_aux_determined_by_complement F.X hj))
        · exact hKLe _ (hFixedPolarTangent.smul _ _ (polar_partitionElement (hXAltLoc j)))
            (hStepSetAux.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hXAltLoc j)) (derived_copy_determined_by_complement F.X k j)))
      have hTK : Filtration2.CancelsOnSteps ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • partitionValue E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine foldr_box_mem hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact hKLe _ (hFixedPolarTangent.smul _ _ (polar_partitionElement (hLU j)))
          (hStepSetAux.smul _ _ (Invariant2.mono (partitionElement_fixedByStabilizer (hLU j)) (other_aux_determined_by_complement F.X hjk)))
      have hFoldInFixedPolar : InFixedPolar ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • partitionValue E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        foldr_box_mem hFixedPolarTangent _ t fun j _ => hFixedPolarTangent.smul _ _ (polar_partitionElement (hLU j))
      have hSumInFixedPolar2 : InFixedPolar ((hU8 F ⊞₂ F.profileTower) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • partitionValue E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        hFixedPolarTangent.box _ hSumInFixedPolar _ hFoldInFixedPolar
      have hBK : Filtration2.CancelsOnSteps ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k) u' F.B :=
        hKLe _ hBN (Invariant2.mono hXVFixesB (base_pair_determined_by_complement F.X k))
      have hXVIndepUCoord : AuxiliaryTheory.PrimeCoordinates.Indep (pair2 F.X.baseCoord7 F.X.V) fun ω => F.X.U ω k :=
        hXVIndepAU.mono (factors_through_self _) (aux_determined_by_aux_pair F.X k)
      have hip : pairing2 F.B ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [MetricCone2.inner_smul_right2, (gram_pair_of_indep_fixed hXVIndepUCoord hXVFixesB).2, mul_zero]
      rw [box_comm ((F.σ k).toNNReal • partitionValue E.w.W fun ω => F.X.U ω k), ← hOpposite.box_add_assoc hSumCancelsOnSteps hTK,
        ZetaTheory.ImportedHeightTransferSite.b_box_add_gram_of_opposite E.S hu hu' hOpposite (hOpposite.compatible_box hSumCancelsOnSteps hTK) hBK hSumInFixedPolar2.mean2 hBN.mean2, hip, add_zero]
      exact ih
  exact hNodupListBound _ (Finset.nodup_toList _)

end AuxiliarySumRemoval

theorem busemann_remove_aux_sum_le (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      E.S.b F.B (E.S.nu2 ((DiscretizationSteps.hU8 F ⊞₂ F.profileTower) ⊞₂ DiscretizationSteps.auxPartitionSum F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu2 (DiscretizationSteps.hU8 F ⊞₂ F.profileTower)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [AuxiliarySumRemoval.busemann_remove_aux_sum F]
  have hβ := E.g.betaPos
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end ZetaTheory.ZeroDensityData2.DiscretizationSteps

end
