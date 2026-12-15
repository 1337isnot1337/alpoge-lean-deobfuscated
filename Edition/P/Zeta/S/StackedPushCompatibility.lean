/- Reading edition
Shows box sums of fixed elements commute under mutual independence and that pushing a
row-stacked family agrees, with zero error, with stacking the row-wise pushes.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.G.GradedFamilyChartAveraging
import P.Zeta.C.CoordinatewiseStabilizerProjection
import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
import P.ZeroEstimates.B.BalancedMapsAndIndependence
import P.ZeroEstimates.C.CenteredFiltrationsAndAdjustedCostBounds
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

def splitByRowEquiv (q : Φ × Fin (r + 1) → ℕ) :
    (∀ α : Φ × Fin (r + 1), ZMod (q α)) ≃ ∀ φ : Φ, ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)) where
  toFun A φ β := A (φ, β.2)
  invFun B α := B α.1 ((), α.2)
  left_inv _ := rfl
  right_inv _ := rfl

namespace StackedPushCompat

theorem foldr_mem_centeredFixedSet {Γ ι : Type} (Z : SampleDomain → Γ) (l : List ι) (u : ι → w.A.M.F)
    (hu : ∀ i, u i ∈ stabilizerSlice w.A Z) : (l.map u).foldr (· ⊞₂ ·) 0 ∈ stabilizerSlice w.A Z := by
  induction l with
  | nil => exact (tangent_realization_stabilizer_slice w.A Z).zero
  | cons i l ih => exact (tangent_realization_stabilizer_slice w.A Z).box _ (hu i) _ ih

theorem boxSum_foldr_comm {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z)
    (l : List ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ stabilizerSlice w.A (Z k)) :
    coneSum Finset.univ (fun k => (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      (l.map fun i => coneSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil =>
    show (Finset.univ.toList.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
    induction (Finset.univ : Finset κ).toList with
    | nil => rfl
    | cons k l ih =>
      show (0 : w.A.M.F) ⊞₂ (l.map fun _ : κ => (0 : w.A.M.F)).foldr (· ⊞₂ ·) 0 = 0
      rw [ih, MetricCone.box_zero]
  | cons i l ih =>
    show coneSum Finset.univ (fun k => u k i ⊞₂ (l.map (u k)).foldr (· ⊞₂ ·) 0) =
      coneSum Finset.univ (fun k => u k i) ⊞₂ (l.map fun i => coneSum Finset.univ fun k => u k i).foldr (· ⊞₂ ·) 0
    rw [← ih]
    exact ((dist_sq_and_box_sum_of_mutually_indep w.A hDataZ (fun k => hu k i)
      fun k => foldr_mem_centeredFixedSet (Z k) l (u k) fun j => hu k j).2).symm

theorem boxSum_comm {κ ι : Type} [Fintype κ] {Γ : κ → Type} {Z : ∀ k, SampleDomain → Γ k} (hDataZ : mutuallyIndep Z)
    (s : Finset ι) (u : κ → ι → w.A.M.F) (hu : ∀ k i, u k i ∈ stabilizerSlice w.A (Z k)) :
    coneSum Finset.univ (fun k => coneSum s (u k)) = coneSum s fun i => coneSum Finset.univ fun k => u k i :=
  boxSum_foldr_comm hDataZ s.toList u hu

theorem smul_box_sum {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • coneSum s x = coneSum s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact MetricCone.smul_zero2 c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [MetricCone.smul_box, ih]

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem isBalanced_shiftMap (v : IntegralProjectivePoint) :
    isBalancedMap fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => addLift a.2 (transformRows v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // addLift a.2 (transformRows v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((transformRows v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [addLift]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [addLift] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem pushed_components_mem (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : StructuralData w (∀ α, ZMod (q α)))
    (X : SampleDomain → (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (hX : Uniform2 X) :
    Y.Y (fun o => addLift (X o).2 (transformRows v (lift (X o).1))) ∈ stabilizerSlice w.A X ∧
      (∀ i, (partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (X o).2) ∈ stabilizerSlice w.A X) ∧
      ρ₀ • partitionValue w.A.toEquivariantModel (fun o => (X o).2) ∈ stabilizerSlice w.A X := by
  have hu : Uniform2 fun o => addLift (X o).2 (transformRows v (lift (X o).1)) := hX.comp (isBalanced_shiftMap v)
  have hL : ∀ i, Loc fun o => prefixRestrict i (X o).2 := fun i => hX.1.comp fun x => prefixRestrict i x.2
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  refine ⟨⟨(Y.fix _ hu).mono fun ω ω' h => by simp only [h], Y.mean _ hu⟩,
    fun i => ⟨(partitionElement_fixedByStabilizer (hL i)).mono fun ω ω' h => by simp only [h], (polar_partitionElement (hL i)).mean2⟩, ?_⟩
  refine ⟨TowerApproximation.fixed_smul ((partitionElement_fixedByStabilizer hL2).mono fun ω ω' h => by simp only [h]) ρ₀, ?_⟩
  rw [Filtration2.degree_smul, (polar_partitionElement hL2).mean2, mul_zero]

end StackedPushCompat

variable {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem pushed_stack_controlled (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (Y : ∀ φ : Φ, StructuralData w (∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))) :
    ControlledApprox (pushNodeFamily q' v ρ₀ (comap2 (splitByRowEquiv q) (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv q)) (StructuralData.stack Y)))
      (comap2 (splitByRowEquiv q') (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv q'))
        (StructuralData.stack fun φ => pushNodeFamily (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))) 0 := by
  intro X hX
  refine (dist_eq_zero.2 ?_).le
  obtain ⟨U, hU, hUX⟩ := exists_nondegenerate_indep (∀ α : Φ × Fin (r + 1), ZMod (q α)) hX.1
  have hPairXUNondeg : Uniform2 (pair2 X U) := nondegenerate_pair_iff.2 ⟨hX, hU, hUX.symm⟩
  have hV : Uniform2 fun o (φ : Φ) => (splitByRowEquiv q' (X o) φ, splitByRowEquiv q (U o) φ) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv ((Equiv.prodCongr (splitByRowEquiv q') (splitByRowEquiv q)).trans
      (Equiv.arrowProdEquivProdArrow Φ (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q' (φ, β.2)))
        (fun φ => ∀ β : Unit × Fin (r + 1), ZMod (q (φ, β.2)))).symm)) (pair2 X U) hPairXUNondeg
  obtain ⟨hPairNondegenerate, hPairFamilyIndep⟩ := (nondegenerate_family_iff (E := fun φ o => (splitByRowEquiv q' (X o) φ, splitByRowEquiv q (U o) φ))).1 hV
  have hmem := fun φ => StackedPushCompat.pushed_components_mem v ρ₀ (Y φ) _ (hPairNondegenerate φ)
  have hL : (pushNodeFamily q' v ρ₀ (comap2 (splitByRowEquiv q) (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv q)) (StructuralData.stack Y))).Y X =
      stabilizerProj X (pushedEval v ρ₀ (comap2 (splitByRowEquiv q) (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv q)) (StructuralData.stack Y)) (pair2 X U)) :=
    push_apply_of_nondegenerate_pair _ X U hPairXUNondeg
  have hR : (comap2 (splitByRowEquiv q') (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv q'))
        (StructuralData.stack fun φ => pushNodeFamily (fun β : Unit × Fin (r + 1) => q' (φ, β.2)) v ρ₀ (Y φ))).Y X =
      coneSum Finset.univ fun φ => stabilizerProj (fun o => splitByRowEquiv q' (X o) φ)
        (pushedEval v ρ₀ (Y φ) (pair2 (fun o => splitByRowEquiv q' (X o) φ) (fun o => splitByRowEquiv q (U o) φ))) := by
    show coneSum _ _ = _
    exact finsetBoxSum_congr fun φ _ => push_apply_of_nondegenerate_pair _ _ _ (hPairNondegenerate φ)
  rw [hL, hR, ← CoordinatewiseProjection.stabilizer_proj_box_sum
    (fun φ => pushedEval v ρ₀ (Y φ) (pair2 (fun o => splitByRowEquiv q' (X o) φ) (fun o => splitByRowEquiv q (U o) φ)))
    (fun o φ => splitByRowEquiv q' (X o) φ) (fun o φ => splitByRowEquiv q (U o) φ) hV
    (fun φ => ⟨pushedEval_mean_zero v ρ₀ (Y φ) _ (hPairNondegenerate φ), pushedEval_fixed v ρ₀ (Y φ) _ (hPairNondegenerate φ)⟩)]
  have hXDeterminedByImage : determinedBy X (fun o (φ : Φ) => splitByRowEquiv q' (X o) φ) := fun ω ω' h => (splitByRowEquiv q').injective h
  have hImageDeterminedByX : determinedBy (fun o (φ : Φ) => splitByRowEquiv q' (X o) φ) X := fun ω ω' h => by simp only [h]
  rw [stabilizer_proj_eq_of_mutual_dep hXDeterminedByImage hImageDeterminedByX]
  congr 1
  have hb : ∀ φ, (coneSum (Finset.range r) fun i =>
      partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ)) ∈
        stabilizerSlice w.A (fun o => (splitByRowEquiv q' (X o) φ, splitByRowEquiv q (U o) φ)) := fun φ =>
    StackedPushCompat.foldr_mem_centeredFixedSet _ _ _ (hmem φ).2.1
  have hbc : ∀ φ, ((coneSum (Finset.range r) fun i =>
      partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ)) ⊞₂
        ρ₀ • partitionValue w.A.toEquivariantModel fun o => splitByRowEquiv q (U o) φ) ∈
        stabilizerSlice w.A (fun o => (splitByRowEquiv q' (X o) φ, splitByRowEquiv q (U o) φ)) := fun φ =>
    (tangent_realization_stabilizer_slice w.A _).box _ (hb φ) _ (hmem φ).2.2
  have hrows : ∀ i, (partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U o)) =
      coneSum Finset.univ fun φ => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ) := by
    intro i
    have hI : mutuallyIndep fun (φ : Φ) o => prefixRestrict i (splitByRowEquiv q (U o) φ) :=
      mutuallyIndep_comp hPairFamilyIndep fun φ z => prefixRestrict i z.2
    have hStepLe12 : ∀ φ : Φ, Loc fun o => prefixRestrict i (splitByRowEquiv q (U o) φ) := fun φ =>
      (hPairNondegenerate φ).1.comp fun z => prefixRestrict i z.2
    have h1 : determinedBy (fun ω (φ : Φ) => prefixRestrict i (splitByRowEquiv q (U ω) φ)) (fun o => prefixRestrict i (U o)) :=
      fun ω ω' h => by
        funext φ p
        exact congrFun h (φ, p.2)
    have h2 : determinedBy (fun o => prefixRestrict i (U o)) (fun ω (φ : Φ) => prefixRestrict i (splitByRowEquiv q (U ω) φ)) :=
      fun ω ω' h => by
        funext p
        exact congrFun (congrFun h p.1) ((), p.2)
    exact ((finset_box_sum_partition_eq_joint w.A hI hStepLe12).trans (partitionElement_eq_of_refines h1 h2)).symm
  have hU' : partitionValue w.A.toEquivariantModel U =
      coneSum Finset.univ fun φ => partitionValue w.A.toEquivariantModel fun o => splitByRowEquiv q (U o) φ := by
    have hI : mutuallyIndep fun (φ : Φ) o => splitByRowEquiv q (U o) φ := mutuallyIndep_comp hPairFamilyIndep fun φ z => z.2
    have hStepLe12 : ∀ φ : Φ, Loc fun o => splitByRowEquiv q (U o) φ := fun φ => (hPairNondegenerate φ).1.comp Prod.snd
    have h1 : determinedBy (fun ω (φ : Φ) => splitByRowEquiv q (U ω) φ) U := fun ω ω' h => by simp only [h]
    have h2 : determinedBy U (fun ω (φ : Φ) => splitByRowEquiv q (U ω) φ) := fun ω ω' h => (splitByRowEquiv q).injective h
    exact ((finset_box_sum_partition_eq_joint w.A hI hStepLe12).trans (partitionElement_eq_of_refines h1 h2)).symm
  calc pushedEval v ρ₀ (comap2 (splitByRowEquiv q) (TransferCertificate.uniform_fibers_equiv (splitByRowEquiv q)) (StructuralData.stack Y)) (pair2 X U)
      = coneSum Finset.univ (fun φ => (Y φ).Y fun o =>
            addLift (splitByRowEquiv q (U o) φ) (transformRows v (lift (splitByRowEquiv q' (X o) φ)))) ⊞₂
          (coneSum (Finset.range r) (fun i => coneSum Finset.univ fun φ =>
              partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ)) ⊞₂
            ρ₀ • coneSum Finset.univ fun φ => partitionValue w.A.toEquivariantModel fun o => splitByRowEquiv q (U o) φ) := by
        show _ ⊞₂ (coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (U o)) ⊞₂
          ρ₀ • partitionValue w.A.toEquivariantModel U) = _
        rw [hU', finsetBoxSum_congr fun i _ => hrows i]
        rfl
    _ = coneSum Finset.univ (fun φ => (Y φ).Y fun o =>
            addLift (splitByRowEquiv q (U o) φ) (transformRows v (lift (splitByRowEquiv q' (X o) φ)))) ⊞₂
          (coneSum Finset.univ (fun φ => coneSum (Finset.range r) fun i =>
              partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ)) ⊞₂
            coneSum Finset.univ fun φ => ρ₀ • partitionValue w.A.toEquivariantModel fun o => splitByRowEquiv q (U o) φ) := by
        rw [StackedPushCompat.boxSum_comm hPairFamilyIndep (Finset.range r)
          (fun φ i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ)) fun φ i => (hmem φ).2.1 i,
          StackedPushCompat.smul_box_sum]
    _ = coneSum Finset.univ fun φ => (Y φ).Y (fun o =>
            addLift (splitByRowEquiv q (U o) φ) (transformRows v (lift (splitByRowEquiv q' (X o) φ)))) ⊞₂
          ((coneSum (Finset.range r) fun i => partitionValue w.A.toEquivariantModel fun o => prefixRestrict i (splitByRowEquiv q (U o) φ)) ⊞₂
            ρ₀ • partitionValue w.A.toEquivariantModel fun o => splitByRowEquiv q (U o) φ) := by
        rw [(dist_sq_and_box_sum_of_mutually_indep w.A hPairFamilyIndep hb fun φ => (hmem φ).2.2).2]
        exact (dist_sq_and_box_sum_of_mutually_indep w.A hPairFamilyIndep (fun φ => (hmem φ).1) hbc).2
    _ = coneSum Finset.univ fun φ =>
          pushedEval v ρ₀ (Y φ) (pair2 (fun o => splitByRowEquiv q' (X o) φ) (fun o => splitByRowEquiv q (U o) φ)) := rfl

end ZetaTheory.GradedFlag
