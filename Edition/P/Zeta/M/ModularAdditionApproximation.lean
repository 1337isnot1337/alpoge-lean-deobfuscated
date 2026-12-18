/- Reading edition
Uses a bound on coordinate overflow probabilities and a partition distance estimate to
compare restricted graded families under modular addition.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.ZeroEstimates.P.PredictionErrorAndPartitionDistance
import P.ZeroEstimates.D.DeterminationAndPartitionDistance
import P.ZeroEstimates.T.TriangularModularRecursion
import P.ZeroEstimates.I.IndependentBoxSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ModularAdditionComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private theorem fixedByStabilizer_of_determinedBy2 {Θ Λ : Type} {Y : SampleDomain → Θ} {Z : SampleDomain → Λ} (h : determinedBy Y Z) {u : w.A.M.F}
    (hu : Invariant2 Y u) : Invariant2 Z u := by
  intro r hr
  apply hu r
  funext ω
  exact h _ _ (congrFun hr ω)

private theorem prob_coordinate_overflow_le {A : SampleDomain → ∀ α, ZMod (q' α)} {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {D : SampleDomain → ∀ α, ZMod (q'' α)} (hA : Uniform2 A) (hI : Indep A D) :
    (prob fun ω => ∃ α ∈ (Finset.univ : Finset σ), q' α ≤ (A ω α).val + (D ω α).val) ≤
      ∑ α, (q'' α : ℝ) / q' α := by
  refine (ZeroEstimates.measure_finset_exists_le_sum Finset.univ
    (fun α ω => q' α ≤ (A ω α).val + (D ω α).val)).trans (Finset.sum_le_sum fun α _ => ?_)
  have hACoordUniform : Uniform2 fun ω => A ω α := ((nondegenerate_family_iff (E := fun α ω => A ω α)).1 hA).1 α
  have hIndepAD : Indep (fun ω => A ω α) (fun ω => ((D ω α).val : ℤ)) :=
    hI.mono (fun ω ω' h => by rw [h]) (fun ω ω' h => by rw [h])
  have hV : ∀ ω, |((((D ω α).val : ℤ)) : ℝ)| ≤ (q'' α : ℝ) := by
    intro ω
    have := ZMod.val_lt (D ω α)
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast this.le
  refine le_trans (FiniteProbability.prob_mono fun ω hω => ?_) (shift_wraparound_prob_le hACoordUniform hIndepAD hV)
  intro heq
  simp only [lift2, shift2] at heq
  have h1 := ZMod.val_lt (A ω α + (((D ω α).val : ℤ) : ZMod (q' α)))
  omega

private theorem dist_paired_partitions_le {Γ Δ : Type} [Fintype Γ] {D : SampleDomain → Δ} {C₁ C₂ : SampleDomain → Γ} (hD : Loc D)
    (h₁ : Loc C₁) (h₂ : Loc C₂) {τ h : ℝ} (hτ : 0 ≤ τ) (hpr : (prob fun o => C₁ o ≠ C₂ o) ≤ τ)
    (hh : Real.log (Fintype.card Γ) ≤ h) :
    dist (partitionValue w.A.toEquivariantModel (pair2 D C₁)) (partitionValue w.A.toEquivariantModel (pair2 D C₂)) ≤ 2 * hKBound6 τ h := by
  have hLocDCFirst : Loc (pair2 D C₁) := FiniteProbability.loc_comp_binary hD h₁ Prod.mk
  have hLocDCSecond : Loc (pair2 D C₂) := FiniteProbability.loc_comp_binary hD h₂ Prod.mk
  have hP : Loc (pair2 (pair2 D C₁) (pair2 D C₂)) := FiniteProbability.loc_comp_binary hLocDCFirst hLocDCSecond Prod.mk
  have e1 : H (pair2 (pair2 D C₁) (pair2 D C₂)) = H (pair2 C₁ (pair2 D C₂)) :=
    entropy_eq_of_mutually_determined hP (FiniteProbability.loc_comp_binary h₁ hLocDCSecond Prod.mk)
      (fun ω ω' he => by
        simp only [pair2, Prod.mk.injEq] at he ⊢
        exact ⟨⟨he.2.1, he.1⟩, he.2⟩)
      (fun ω ω' he => by
        simp only [pair2, Prod.mk.injEq] at he ⊢
        exact ⟨he.1.2, he.2⟩)
  have e2 : H (pair2 (pair2 D C₁) (pair2 D C₂)) = H (pair2 C₂ (pair2 D C₁)) :=
    entropy_eq_of_mutually_determined hP (FiniteProbability.loc_comp_binary h₂ hLocDCFirst Prod.mk)
      (fun ω ω' he => by
        simp only [pair2, Prod.mk.injEq] at he ⊢
        exact ⟨he.2, ⟨he.2.1, he.1⟩⟩)
      (fun ω ω' he => by
        simp only [pair2, Prod.mk.injEq] at he ⊢
        exact ⟨he.2.2, he.1⟩)
  have hLogCardLe : Real.log ((Finset.univ : Finset Γ).card : ℝ) ≤ h := by rw [Finset.card_univ]; exact hh
  have hBoundFirst := conditional_entropy_le_error_sq h₁ hLocDCSecond Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hpr hLogCardLe
  have hDisagreeLe : (prob fun o => C₂ o ≠ C₁ o) ≤ τ := by
    simpa only [ne_comm] using hpr
  have hBoundSecond := conditional_entropy_le_error_sq h₂ hLocDCFirst Prod.snd Finset.univ (fun _ => Finset.mem_univ _) hτ hDisagreeLe hLogCardLe
  rw [← e1] at hBoundFirst
  rw [← e2] at hBoundSecond
  have hKBoundNonneg : 0 ≤ hKBound6 τ h := Real.sqrt_nonneg _
  have s1 : √(H (pair2 (pair2 D C₁) (pair2 D C₂)) - H (pair2 D C₂)) ≤ hKBound6 τ h :=
    (Real.sqrt_le_sqrt hBoundFirst).trans_eq (Real.sqrt_sq hKBoundNonneg)
  have s2 : √(H (pair2 (pair2 D C₁) (pair2 D C₂)) - H (pair2 D C₁)) ≤ hKBound6 τ h :=
    (Real.sqrt_le_sqrt hBoundSecond).trans_eq (Real.sqrt_sq hKBoundNonneg)
  have hd := dist_partition_element_le (W := w.A.toEquivariantModel) hLocDCFirst hLocDCSecond
  linarith

theorem restrict_le_stack_of_modular_add (ρ : ℝ≥0) (y : StructuralData w (∀ α, ZMod (q α))) {q'' : σ → ℕ} [∀ α, NeZero (q'' α)]
    {S : ℝ} (hS : Real.log (∏ α, (q α : ℝ)) ≤ S) :
    Le (fun (a : ∀ α, ZMod (q' α)) (d : ∀ α, ZMod (q'' α)) => liftAdd a d) (restrict2 ρ q' y)
      (StructuralData.stack fun α => (StructuralData.scaledPartitionFamily ρ : StructuralData w (ZMod (q'' α))))
      (2 * ρ * hKBound6 (∑ α, (q'' α : ℝ) / q' α) S) := by
  classical
  refine ⟨fun d => ⟨fun a a' he => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod (q' α)), ?_⟩⟩,
    fun A D hAData => ?_⟩
  · have := congrFun he α
    simp only [liftAdd] at this
    exact add_right_cancel this
  · funext α
    simp [liftAdd]
  obtain ⟨hAUniform, hDUniform, hIndep16⟩ := nondegenerate_pair_iff.1 hAData
  obtain ⟨C, hCData, hCConst⟩ := exists_nondegenerate_indep (∀ α, ZMod (q α)) hAData.1
  have hT : Uniform2 fun o => (C o, (A o, D o)) := nondegenerate_pair_iff.2 ⟨hCData, hAData, hCConst⟩
  let e1 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((p.2.1, p.1), p.2.2)
      invFun := fun r => (r.1.2, (r.1.1, r.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hACDUniform : Uniform2 fun o => ((A o, C o), D o) := Locality.nondegenerate_comp_equiv hT e1
  obtain ⟨hAC, -, hIndepD2⟩ := nondegenerate_pair_iff.1 hACDUniform
  let e2 : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × (∀ α, ZMod (q'' α)) :=
    { toFun := fun p => ((liftAdd p.2.1 p.2.2,
        fun α => liftAdd p.1 p.2.1 α - ((liftAdd p.2.1 p.2.2 α).val : ZMod (q α))), p.2.2)
      invFun := fun r => (fun α => r.1.2 α + ((r.1.1 α).val : ZMod (q α)) -
          ((r.1.1 α - ((r.2 α).val : ZMod (q' α))).val : ZMod (q α)),
        (fun α => r.1.1 α - ((r.2 α).val : ZMod (q' α)), r.2))
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) (Prod.ext (funext fun α => ?_) rfl) <;>
          simp [liftAdd]
      right_inv := by
        rintro ⟨⟨a, c⟩, d⟩
        refine Prod.ext (Prod.ext (funext fun α => ?_) (funext fun α => ?_)) rfl <;>
          simp [liftAdd] }
  let liftAddEquiv : (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) ≃
      (∀ α, ZMod (q α)) × ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q'' α))) :=
    { toFun := fun p => (liftAdd p.1 p.2.1, p.2)
      invFun := fun r => (fun α => r.1 α - ((r.2.1 α).val : ZMod (q α)), r.2)
      left_inv := by
        rintro ⟨c, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [liftAdd]
      right_inv := by
        rintro ⟨b, a, d⟩
        refine Prod.ext (funext fun α => ?_) rfl
        simp [liftAdd] }
  set B : SampleDomain → ∀ α, ZMod (q α) := fun o => liftAdd (C o) (A o) with hB
  set A' : SampleDomain → ∀ α, ZMod (q' α) := fun o => liftAdd (A o) (D o) with hA'
  set C' : SampleDomain → ∀ α, ZMod (q α) := fun o α => B o α - ((A' o α).val : ZMod (q α)) with hC'
  set C'' : SampleDomain → ∀ α, ZMod (q α) := fun o α => C o α - ((D o α).val : ZMod (q α)) with hC''
  have hAPrimeCDUniform : Uniform2 fun o => ((A' o, C' o), D o) := Locality.nondegenerate_comp_equiv hT e2
  obtain ⟨hNondegB3, -, hIndepB2⟩ := nondegenerate_pair_iff.1 hAPrimeCDUniform
  have hBADUniform : Uniform2 fun o => (B o, (A o, D o)) := Locality.nondegenerate_comp_equiv hT liftAddEquiv
  have hBUniform : Uniform2 B := (nondegenerate_pair_iff.1 hBADUniform).1
  have hNondegC : Uniform2 C' := (nondegenerate_pair_iff.1 hNondegB3).2.1
  have hIndepDAC : Indep D (pair2 A C) := hIndepD2.symm
  have hIndepDPrime : Indep D (pair2 A' C') := hIndepB2.symm
  have hCDetByAC : determinedBy C (pair2 A C) := fun ω ω' h => (Prod.mk.inj h).2
  have hADetByAC : determinedBy A (pair2 A C) := fun ω ω' h => (Prod.mk.inj h).1
  have hDetC2 : determinedBy C' (pair2 A' C') := fun ω ω' h => (Prod.mk.inj h).2
  have hAPrimeDetBy : determinedBy A' (pair2 A' C') := fun ω ω' h => (Prod.mk.inj h).1
  have hIndepDCUnprimed : Indep D C := hIndepDAC.mono (fun _ _ h => h) hCDetByAC
  have hIndepDC : Indep D C' := hIndepDPrime.mono (fun _ _ h => h) hDetC2
  have hBEq : (fun o => liftAdd (C' o) (A' o)) = B := by
    funext o α
    simp [liftAdd, hC']
  have hBDetByAC : determinedBy B (pair2 A C) := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show liftAdd (C ω) (A ω) = liftAdd (C ω') (A ω')
    rw [h1, h2]
  have hBDetByPrimes : determinedBy B (pair2 A' C') := fun ω ω' h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← congrFun hBEq ω, ← congrFun hBEq ω']
    show liftAdd (C' ω) (A' ω) = liftAdd (C' ω') (A' ω')
    rw [h1, h2]
  have hDisagreeSum : (prob fun o => C'' o ≠ C' o) ≤ ∑ α, (q'' α : ℝ) / q' α := by
    refine le_trans (FiniteProbability.prob_mono fun ω hDisagree => ?_) (prob_coordinate_overflow_le hAUniform hIndep16)
    by_contra hcon
    push Not at hcon
    apply hDisagree
    funext α
    have hlt := hcon α (Finset.mem_univ _)
    have hd : (((D ω α).val : ZMod (q' α))).val = (D ω α).val := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hValAdd : (A ω α + ((D ω α).val : ZMod (q' α))).val = (A ω α).val + (D ω α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    show C ω α - ((D ω α).val : ZMod (q α)) =
      (C ω α + ((A ω α).val : ZMod (q α))) - (((A ω α + ((D ω α).val : ZMod (q' α))).val : ℕ) : ZMod (q α))
    rw [hValAdd, Nat.cast_add]
    ring
  have hs0 : 0 ≤ ∑ α, (q'' α : ℝ) / q' α := Finset.sum_nonneg fun α _ => by positivity
  have hcard : Real.log (Fintype.card (∀ α, ZMod (q α)) : ℝ) ≤ S := by
    have : (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
      simp [Fintype.card_pi, ZMod.card]
    rw [this]; exact hS
  have hLocC : Loc C'' := FiniteProbability.loc_comp_binary hCData.1 hDUniform.1 fun c d α => c α - ((d α).val : ZMod (q α))
  have hMain := dist_paired_partitions_le (w := w) hDUniform.1 hLocC hNondegC.1 hs0 hDisagreeSum hcard
  have hPartEq : partitionValue w.A.toEquivariantModel (pair2 D C) = partitionValue w.A.toEquivariantModel (pair2 D C'') := by
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hC''] at this
      rw [h1] at this
      exact sub_left_inj.mp this
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      simp only [hC'', h1, h2]
  set P := (StructuralData.stack fun α => (StructuralData.scaledPartitionFamily ρ : StructuralData w (ZMod (q'' α)))).Y D with hPEq
  have hFixD : Invariant2 D P := (StructuralData.stack fun α => (StructuralData.scaledPartitionFamily ρ : StructuralData w (ZMod (q'' α)))).fix D hDUniform
  have hMeanZero : P.mean2 = 0 := (StructuralData.stack fun α => (StructuralData.scaledPartitionFamily ρ : StructuralData w (ZMod (q'' α)))).mean D hDUniform
  have hPEqScaled : P = ρ • partitionValue w.A.toEquivariantModel D := by
    have hpi := (nondegenerate_family_iff (E := fun α o => D o α)).1 hDUniform
    show (coneSum Finset.univ fun α => ρ • partitionValue w.A.toEquivariantModel (fun o => D o α)) = ρ • partitionValue w.A.toEquivariantModel D
    rw [← AuxiliaryTheory.PrimeCoordinates.smul_box_sum, ZeroEstimates.finset_box_sum_partition_eq_joint (A := w.A) hpi.2 (fun α => (hpi.1 α).1)]
  set R := swapLiftModulusFamily ρ q' y with hR
  have hYEq : (restrict2 ρ q' y).Y A = stabilizerProj A (R.Y (pair2 A C)) := push_apply_of_nondegenerate_pair R A C hAC
  have hRestrictY : (restrict2 ρ q' y).Y A' = stabilizerProj A' (R.Y (pair2 A' C')) := push_apply_of_nondegenerate_pair R A' C' hNondegB3
  have hu : R.Y (pair2 A C) = y.Y B ⊞₂ ρ • partitionValue w.A.toEquivariantModel C := rfl
  have hu' : R.Y (pair2 A' C') = y.Y B ⊞₂ ρ • partitionValue w.A.toEquivariantModel C' := by
    show y.Y (fun o => liftAdd (C' o) (A' o)) ⊞₂ _ = _
    rw [hBEq]
  have hFixAC : Invariant2 (pair2 A C) (ρ • partitionValue w.A.toEquivariantModel C) :=
    fixedByStabilizer_of_determinedBy2 hCDetByAC (StructuralData.scaledPartition_fixed (w := w) ρ C hCData)
  have hFixedPrime : Invariant2 (pair2 A' C') (ρ • partitionValue w.A.toEquivariantModel C') :=
    fixedByStabilizer_of_determinedBy2 hDetC2 (StructuralData.scaledPartition_fixed (w := w) ρ C' hNondegC)
  have hFixACY : Invariant2 (pair2 A C) (y.Y B) := fixedByStabilizer_of_determinedBy2 hBDetByAC (y.fix B hBUniform)
  have hYFixed2 : Invariant2 (pair2 A' C') (y.Y B) := fixedByStabilizer_of_determinedBy2 hBDetByPrimes (y.fix B hBUniform)
  have e_1 : stabilizerProj (pair2 D A) (P ⊞₂ R.Y (pair2 A C)) = P ⊞₂ stabilizerProj A (R.Y (pair2 A C)) :=
    pair_proj_box_of_indep (W := w.A.toEquivariantModel) hIndepDAC hADetByAC (polar_of_firstMoment_eq_zero hMeanZero) hFixD (R.fix _ hAC)
  have e_2 : stabilizerProj (pair2 D A') (P ⊞₂ R.Y (pair2 A' C')) = P ⊞₂ stabilizerProj A' (R.Y (pair2 A' C')) :=
    pair_proj_box_of_indep (W := w.A.toEquivariantModel) hIndepDPrime hAPrimeDetBy (polar_of_firstMoment_eq_zero hMeanZero) hFixD (R.fix _ hNondegB3)
  have hProjEq : ∀ v : w.A.M.F, stabilizerProj (pair2 D A') v = stabilizerProj (pair2 D A) v := by
    refine stabilizer_proj_eq_of_mutual_dep (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 ?_
      show liftAdd (A ω) (D ω) = liftAdd (A ω') (D ω')
      rw [h1, h2]
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      refine Prod.ext h1 (funext fun α => ?_)
      have := congrFun h2 α
      simp only [hA', liftAdd, h1] at this
      exact add_right_cancel this
  have hN := (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hIndepDAC (polar_of_firstMoment_eq_zero hMeanZero) hFixD hFixAC hFixACY).2
  have hN' := (dist_box_and_assoc_of_indep (W := w.A.toEquivariantModel) hIndepDPrime (polar_of_firstMoment_eq_zero hMeanZero) hFixD hFixedPrime hYFixed2).2
  calc dist ((restrict2 ρ q' y).Y A ⊞₂ P) ((restrict2 ρ q' y).Y A' ⊞₂ P)
      = dist (P ⊞₂ (restrict2 ρ q' y).Y A) (P ⊞₂ (restrict2 ρ q' y).Y A') := by
        rw [box_comm ((restrict2 ρ q' y).Y A), box_comm ((restrict2 ρ q' y).Y A')]
    _ = dist (stabilizerProj (pair2 D A) (P ⊞₂ R.Y (pair2 A C))) (stabilizerProj (pair2 D A) (P ⊞₂ R.Y (pair2 A' C'))) := by
        rw [hYEq, hRestrictY, ← e_1, ← e_2, hProjEq]
    _ ≤ dist (P ⊞₂ R.Y (pair2 A C)) (P ⊞₂ R.Y (pair2 A' C')) := ForwardStep.dist_stabilizerProj_le _ _ _
    _ = dist ((P ⊞₂ ρ • partitionValue w.A.toEquivariantModel C) ⊞₂ y.Y B) ((P ⊞₂ ρ • partitionValue w.A.toEquivariantModel C') ⊞₂ y.Y B) := by
        rw [hu, hu', box_comm (y.Y B), box_comm (y.Y B), hN, hN']
    _ ≤ dist (P ⊞₂ ρ • partitionValue w.A.toEquivariantModel C) (P ⊞₂ ρ • partitionValue w.A.toEquivariantModel C') + dist (y.Y B) (y.Y B) :=
        MetricCone.dist_box_eq_of_compatible _ _ _ _
    _ = ρ * dist (partitionValue w.A.toEquivariantModel (pair2 D C'')) (partitionValue w.A.toEquivariantModel (pair2 D C')) := by
        rw [dist_self, add_zero, hPEqScaled, ← MetricCone.smul_box, ← MetricCone.smul_box,
          ← (partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hIndepDCUnprimed).1, ← (partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hIndepDC).1,
          MetricCone.dist_smul_smul, hPartEq]
    _ ≤ ρ * (2 * hKBound6 (∑ α, (q'' α : ℝ) / q' α) S) := mul_le_mul_of_nonneg_left hMain ρ.2
    _ = 2 * ρ * hKBound6 (∑ α, (q'' α : ℝ) / q' α) S := by ring

end ZetaTheory.ModularAdditionComparison
