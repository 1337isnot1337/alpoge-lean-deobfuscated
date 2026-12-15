/- Reading edition
Defines a per-coordinate interpolation layer, evaluates the reweighted product family
through it, and shows the pushed product is controlled by the root-sum-square of
coordinatewise errors.
-/

module
public import P.Zeta.F.FrameGramDefinitions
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

namespace ZetaTheory.BlockIndex3.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)]

private def subVal (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem is_balanced_map_sub_val (n m : ℕ) [NeZero n] [NeZero m] : isBalancedMap (subVal n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // subVal n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [subVal]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [subVal] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def interpLayer (lam c : ℝ≥0) (F : ∀ α, StructuralData w (ZMod (q α))) (G : ∀ α, StructuralData w (ZMod (q' α))) (α : σ) :
    StructuralData w (ZMod (q α) × ZMod (q' α)) :=
  reweight lam Prod.snd
    (add (comap2 (subVal (q α) (q' α)) (is_balanced_map_sub_val (q α) (q' α)) (F α))
      (comap2 Prod.snd snd_isBalanced (StructuralData.smul c (G α))))

private theorem reweightProduct_eval (lam c : ℝ≥0) (F : ∀ α, StructuralData w (ZMod (q α))) (G : ∀ α, StructuralData w (ZMod (q' α)))
    (V : SampleDomain → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (hV : Uniform2 V) :
    (reweightProduct lam c (StructuralData.stack F) (StructuralData.stack G)).Y V =
      (comap2 (piProdEquiv (Γ := fun α => ZMod (q α)) (Φ := fun α => ZMod (q' α))) (TransferCertificate.uniform_fibers_equiv _)
        (StructuralData.stack (interpLayer lam c F G))).Y V := by
  have hW : Uniform2 fun o α => ((V o).1 α, (V o).2 α) := Locality.nondegenerate_comp_equiv hV piProdEquiv
  obtain ⟨hWNondegenerate, hWIndep⟩ := nondegenerate_family_iff.1 hW
  have hU : Uniform2 fun o α => (V o).2 α := Locality.nondegenerate_snd_of_pair (E := fun o => (V o).1) hV
  obtain ⟨hUNondegenerate, hUIndep⟩ := nondegenerate_family_iff.1 hU
  have hS : ∀ α, Uniform2 fun o => subVal (q α) (q' α) ((V o).1 α, (V o).2 α) := fun α =>
    nondegenerate_comp_balanced (is_balanced_map_sub_val (q α) (q' α)) _ (hWNondegenerate α)
  have ha : ∀ α, (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α))) ∈
      stabilizerSlice w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨Invariant2.mono ((F α).fix _ (hS α)) (fun ω ω' h => congrArg (subVal (q α) (q' α)) h),
      (F α).mean _ (hS α)⟩
  have hg : ∀ α, (G α).Y (fun o => (V o).2 α) ∈ stabilizerSlice w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨Invariant2.mono ((G α).fix _ (hUNondegenerate α)) (fun ω ω' h => congrArg Prod.snd h), (G α).mean _ (hUNondegenerate α)⟩
  have hu : ∀ α, partitionValue w.A.toEquivariantModel (fun o => (V o).2 α) ∈
      stabilizerSlice w.A (fun o => ((V o).1 α, (V o).2 α)) := fun α =>
    ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hUNondegenerate α).1) (fun ω ω' h => congrArg Prod.snd h), partitionElement_firstMoment_zero _ (hUNondegenerate α).1⟩
  have hC := fun α => tangent_realization_stabilizer_slice w.A (fun o => ((V o).1 α, (V o).2 α))
  have hSndSplit : partitionValue w.A.toEquivariantModel (fun o => (V o).2) =
      coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel (fun o => (V o).2 α) :=
    (finset_box_sum_partition_eq_joint w.A hUIndep fun α => (hUNondegenerate α).1).symm
  show ((coneSum Finset.univ (fun α => (F α).Y (fun o => (V o).1 α - (((V o).2 α).val : ZMod (q α)))) ⊞₂
      c • coneSum Finset.univ (fun α => (G α).Y (fun o => (V o).2 α))) ⊞₂
      lam • partitionValue w.A.toEquivariantModel (fun o => (V o).2)) = _
  rw [hSndSplit, PrimeCoordinates.smul_box_sum, PrimeCoordinates.smul_box_sum,
    (dist_sq_and_box_sum_of_mutually_indep w.A hWIndep ha fun α => (hC α).smul c _ (hg α)).2,
    (dist_sq_and_box_sum_of_mutually_indep w.A hWIndep (fun α => (hC α).box _ (ha α) _ ((hC α).smul c _ (hg α)))
      fun α => (hC α).smul lam _ (hu α)).2]
  rfl

theorem reweightProduct_controlled (lam c : ℝ≥0) {F H : ∀ α, StructuralData w (ZMod (q α))} {G : ∀ α, StructuralData w (ZMod (q' α))}
    {e : σ → ℝ} (he : ∀ α, 0 ≤ e α)
    (h : ∀ α (Z : SampleDomain → ZMod (q α)) (X' : SampleDomain → ZMod (q' α)), Uniform2 (fun o => (Z o, X' o)) →
      dist (stabilizerProj Z (((F α).Y (fun o => Z o - ((X' o).val : ZMod (q α))) ⊞₂ c • (G α).Y X') ⊞₂
        lam • partitionValue w.A.toEquivariantModel X')) ((H α).Y Z) ≤ e α) :
    ControlledApprox (push (reweightProduct lam c (StructuralData.stack F) (StructuralData.stack G))) (StructuralData.stack H) (√(∑ α, e α ^ 2)) := by
  have hNondegAll : ∀ X : SampleDomain → (∀ α, ZMod (q α)), Uniform2 X →
      (push (reweightProduct lam c (StructuralData.stack F) (StructuralData.stack G))).Y X =
        (StructuralData.stack fun α => push (interpLayer lam c F G α)).Y X := by
    intro X hX
    rw [← push_comap_stack_comm (interpLayer lam c F G) X hX]
    show pushY _ X = pushY _ X
    unfold pushY
    split_ifs with hU
    · rw [reweightProduct_eval lam c F G _ hU.choose_spec]
    · rfl
  have hPushControlledApprox : ∀ α, ControlledApprox (push (interpLayer lam c F G α)) (H α) (e α) := by
    intro α Z hZProp
    obtain ⟨X', hX', hXIndep⟩ := exists_nondegenerate_indep (ZMod (q' α)) hZProp.1
    have hJointNondeg : Uniform2 (pair2 Z X') := nondegenerate_pair_iff.2 ⟨hZProp, hX', hXIndep.symm⟩
    rw [push_apply_of_nondegenerate_pair _ Z X' hJointNondeg]
    exact h α Z X' hJointNondeg
  intro X hX
  rw [hNondegAll X hX]
  exact ControlledApprox.stack hPushControlledApprox X hX

end ZetaTheory.BlockIndex3.ProductInterpolation
