/- Reading edition
Defines the map adding a lifted residue to a ZMod component, shows it is balanced, and
proves that changing modulus on stacked families yields a controlled approximation with
error √(∑ eα²) from projected distance bounds.
-/

module
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.C.ControlledApproximationStability
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def addLiftedVal (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 + ((p.2.val : ℕ) : ZMod n)

private theorem addLiftedVal_isBalanced (n m : ℕ) [NeZero n] [NeZero m] : isBalancedMap (addLiftedVal n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // addLiftedVal n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c - ((x.val : ℕ) : ZMod n), x), by simp [addLiftedVal]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [addLiftedVal] at h
        apply Subtype.ext
        apply Prod.ext
        · show c - ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def reweightedPairFamily (θ : ℝ≥0) (F : ∀ α, StructuralData w (ZMod (q α))) (α : σ) : StructuralData w (ZMod (q α) × ZMod (q' α)) :=
  doubleReweightAndCut 2 Prod.fst Prod.snd
    (reweight θ Prod.snd (comap2 (addLiftedVal (q α) (q' α)) (addLiftedVal_isBalanced (q α) (q' α)) (F α)))

private theorem stack_liftModulus_Y_eq_comap (θ : ℝ≥0) (F : ∀ α, StructuralData w (ZMod (q α)))
    (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : Uniform2 V) :
    (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' (StructuralData.stack F))).Y V =
      (comap2 (piProdEquiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (TransferCertificate.uniform_fibers_equiv _)
        (StructuralData.stack (reweightedPairFamily θ F))).Y V := by
  have hW : Uniform2 fun o α => ((V o).1 α, (V o).2 α) := Locality.nondegenerate_comp_equiv hV piProdEquiv
  obtain ⟨hWNondeg, hWIndep⟩ := nondegenerate_family_iff.1 hW
  have hX : Uniform2 fun o α => (V o).1 α := Locality.nondegenerate_fst_of_pair (E' := fun o => (V o).2) hV
  have hU : Uniform2 fun o α => (V o).2 α := Locality.nondegenerate_snd_of_pair (E := fun o => (V o).1) hV
  obtain ⟨hXNondeg, hXIndep2⟩ := nondegenerate_family_iff.1 hX
  obtain ⟨hUNondeg, hUIndep⟩ := nondegenerate_family_iff.1 hU
  have hS : ∀ α, Uniform2 fun o => addLiftedVal (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    nondegenerate_comp_balanced (addLiftedVal_isBalanced (q α) (q' α)) _ (hWNondeg α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α))) ∈
      stabilizerSlice w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨Invariant2.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (addLiftedVal (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hu : ∀ α, partitionValue w.A.toEquivariantModel (fun o => (V o).2 α) ∈
      stabilizerSlice w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hUNondeg α).1) (fun ω ω' h => congrArg Prod.snd h), partitionElement_firstMoment_zero _ (hUNondeg α).1⟩
  have hx : ∀ α, partitionValue w.A.toEquivariantModel (fun o => (V o).1 α) ∈
      stabilizerSlice w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hXNondeg α).1) (fun ω ω' h => congrArg Prod.fst h), partitionElement_firstMoment_zero _ (hXNondeg α).1⟩
  have hC := fun α => tangent_realization_stabilizer_slice w.A (fun o => ((V o).1 α, (V o).2 α))
  have hSndSplit : partitionValue w.A.toEquivariantModel (fun o => (V o).2) =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (fun o => (V o).2 α) :=
    (finset_box_sum_partition_eq_joint w.A hUIndep fun α => (hUNondeg α).1).symm
  have hFstSplit : partitionValue w.A.toEquivariantModel (fun o => (V o).1) =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (fun o => (V o).1 α) :=
    (finset_box_sum_partition_eq_joint w.A hXIndep2 fun α => (hXNondeg α).1).symm
  have hP : Uniform2 fun o => piProdEquiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α)) (V o) := hW
  show cut2 w.A.toEquivariantModel 2 _ = (StructuralData.stack fun α => cutOutInWeight 2 _).Y _
  rw [← zeroSet_stack_comm 2 _ _ hP]
  show cut2 w.A.toEquivariantModel 2 _ = cut2 w.A.toEquivariantModel 2 _
  congr 1
  show ((coneSum Finset.univ (fun α => (F α).Y (fun o => (V o).1 α + (((V o).2 α).val : ZMod (q α)))) ⊞₂
      θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2)) ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).1)) ⊞₂
      (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (V o).2) = _
  rw [hSndSplit, hFstSplit, PrimeCoordinates.smul_box_sum, PrimeCoordinates.smul_box_sum, PrimeCoordinates.smul_box_sum,
    (dist_sq_and_box_sum_of_mutually_indep w.A hWIndep ha fun α => (hC α).smul θ _ (hu α)).2,
    (dist_sq_and_box_sum_of_mutually_indep w.A hWIndep (fun α => (hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α)))
      fun α => (hC α).smul 2 _ (hx α)).2,
    (dist_sq_and_box_sum_of_mutually_indep w.A hWIndep (fun α => (hC α).box _ ((hC α).box _ (ha α) _ ((hC α).smul θ _ (hu α))) _
      ((hC α).smul 2 _ (hx α))) fun α => (hC α).smul 2 _ (hu α)).2]
  rfl

theorem changeModulus_stack_controlled_of_dist (θ : ℝ≥0) {F G : ∀ α, StructuralData w (ZMod (q α))} {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : SampleDomain → ZMod (q α)) (X' : SampleDomain → ZMod (q' α)), Uniform2 (fun o => (Z o, X' o)) →
      dist (stabilizerProj Z (cut2 w.A.toEquivariantModel 2
        ((F α).Y (fun o => Z o + ((X' o).val : ZMod (q α))) ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂
          (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X'))) ((G α).Y Z) ≤ e α) :
    ControlledApprox (changeModulus θ q' (StructuralData.stack F)) (StructuralData.stack G) (√(∑ α, e α ^ 2)) := by
  have hNondegAll : ∀ X : SampleDomain → (∀ α, ZMod (q α)), Uniform2 X →
      (changeModulus θ q' (StructuralData.stack F)).Y X = (StructuralData.stack fun α => push (reweightedPairFamily (q' := q') θ F α)).Y X := by
    intro X hX
    rw [← push_comap_stack_comm (reweightedPairFamily (q' := q') θ F) X hX]
    show pushY _ X = pushY _ X
    unfold pushY
    split_ifs with hU
    · rw [stack_liftModulus_Y_eq_comap θ F _ hU.choose_spec]
    · rfl
  have hPushProp : ∀ α, ControlledApprox (push (reweightedPairFamily (q' := q') θ F α)) (G α) (e α) := by
    intro α Z hZProp
    obtain ⟨X', hX', hXIndep⟩ := exists_nondegenerate_indep (ZMod (q' α)) hZProp.1
    have hJointNondeg : Uniform2 (pair2 Z X') := nondegenerate_pair_iff.2 ⟨hZProp, hX', hXIndep.symm⟩
    rw [push_apply_of_nondegenerate_pair _ Z X' hJointNondeg]
    exact h α Z X' hJointNondeg
  intro X hX
  rw [hNondegAll X hX]
  exact ControlledApprox.stack hPushProp X hX

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
