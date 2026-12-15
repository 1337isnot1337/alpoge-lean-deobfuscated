/- Reading edition
Shows the lifted residue map respects equality of inputs and compares stage pairings after
replacing one variable by a difference with a variable at a prime power dividing level.
-/

module
public import P.AuxiliaryBounds.S.SphereCapRectangleAndRowUpdates
public import P.AuxiliaryBounds.S.StageFactorAdaptedPairing
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.F.FieldMixedRowsAndAdaptedPaths
public import P.AuxiliaryBounds.P.PolarOutputClosureAndIsometry
public import P.AuxiliaryBounds.D.DisjointSupportPairingMonotonicity
public import P.AuxiliaryBounds.D.DisjointBlockIndependence
public import P.AuxiliaryBounds.R.ResidueLiftIndependence
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions
public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.SwapComparison
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory.PrimeCoordinates.Locality AuxiliaryTheory.PrimeCoordinates.DigitPartitions ZeroEstimates.Field.Quantitative2.LowerBound.DisjointBlockIndependence ZeroEstimates.Field.Quantitative2.LowerBound.ResidueIndependence

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem residueLiftMap_congr (p : Place2 L) {w : Setup2 L} {N : ℕ} (Z : SampleDomain → ResidueVector w.D N) {o o' : SampleDomain} (h : Z o = Z o') :
    residueLiftMap p Z o = residueLiftMap p Z o' := by
  have e : w.galoisIntegerLift 1 Z o = w.galoisIntegerLift 1 Z o' := by
    show lift2 _ (Z o) = lift2 _ (Z o')
    rw [h]
  unfold residueLiftMap
  rw [e]

theorem loc_of_depends_on {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (hDataZ : Loc Z) (h : determinedBy Z' Z) : Loc Z' := by
  obtain ⟨I, hI⟩ := hDataZ
  exact ⟨I, fun o o' hEq => h o o' (hI hEq)⟩

theorem stagePairing_swap_le (w : Setup2 L) (p : Place2 L) {sc : InfiniteDepthScaling} {ν : Type} [Fintype ν] [DecidableEq ν] {AlgNumbers : ν → ℕ}
    [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ} (Λ : w.StructuralData sc ν AlgNumbers a tolerance2)
    (X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)) (hX : Uniform2 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) (hPrimeDvd : underlyingPrime p ∣ AlgNumbers y)
    {κ : Type} [Fintype κ] [DecidableEq κ] (pos : κ → ν) (hpos : Function.Injective pos) (α₀ : κ)
    (hα₀ : pos α₀ = x) (hy : y ∉ Set.range pos) (s : κ → ℝ≥0) :
    (w.stageFactor p).b (Λ.point2 X) ((w.stageFactor p).nu2 (mixRows w.W (Function.update (fun α => residueLiftMap p (X (pos α))) α₀
        (fun o => residueLiftMap p (X x) o - residueLiftMap p (X y) o)) s)) ≤
      (w.stageFactor p).b (Λ.point2 X) (stageResidueMixture w p X (Function.update pos α₀ y) s) := by
  classical
  haveI : w.W.IsDense := ZeroEstimates.Field.Ext.isDense w.toExt
  obtain ⟨hNondegEach, -⟩ := nondegenerate_family_iff.1 hX
  have hcg : ∀ γ γ' : ν, γ = γ' → residueLiftMap p (X γ) = residueLiftMap p (X γ') := by rintro γ _ rfl; rfl
  have hpx : ∀ α, α ≠ α₀ → pos α ≠ x := fun α hα h => hα (hpos (h.trans hα₀.symm))
  have hpy : ∀ α, pos α ≠ y := fun α h => hy ⟨α, h⟩
  have hsub : ∀ (S : Finset ν) (γ : ν) (hγ : γ ∈ S) {o o' : SampleDomain},
      (fun (δ : S) => X δ o) = (fun (δ : S) => X δ o') → X γ o = X γ o' :=
    fun S γ hγ o o' h => congrFun h ⟨γ, hγ⟩
  set D : SampleDomain → algClosureZMod p.1.P := fun o => residueLiftMap p (X x) o - residueLiftMap p (X y) o with hD
  set Z₁ : κ → SampleDomain → algClosureZMod p.1.P := Function.update (fun α => residueLiftMap p (X (pos α))) α₀ D with hZOneCondition
  set Z₂ : κ → SampleDomain → algClosureZMod p.1.P := Function.update (fun α => residueLiftMap p (X (pos α))) α₀ (residueLiftMap p (X y)) with hZNondeg3
  set Z' : κ → SampleDomain → Option (ResidueVector w.D (AlgNumbers x)) := fun α o => if α = α₀ then some (X x o) else none with hZ'
  let S : κ → Finset ν := fun α => if α = α₀ then {x, y} else {pos α}
  have hS : Pairwise fun α β => Disjoint (S α) (S β) := by
    intro α β hαβ
    by_cases hα : α = α₀
    · have hβ : β ≠ α₀ := fun h => hαβ (hα.trans h.symm)
      simp only [S, if_pos hα, if_neg hβ, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨hpx β hβ, hpy β⟩
    · by_cases hβ : β = α₀
      · simp only [S, if_neg hα, if_pos hβ, Finset.disjoint_singleton_left, Finset.mem_insert,
          Finset.mem_singleton, not_or]
        exact ⟨hpx α hα, hpy α⟩
      · simp only [S, if_neg hα, if_neg hβ, Finset.disjoint_singleton_left, Finset.mem_singleton]
        exact hpos.ne hαβ
  have hxS : x ∈ S α₀ := by simp [S]
  have hyS : y ∈ S α₀ := by simp [S]
  have hpS : ∀ α, α ≠ α₀ → pos α ∈ S α := fun α hα => by simp [S, hα]
  have hf₁ : ∀ α, determinedBy (fun o => (Z₁ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [hZOneCondition, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, hD, residueLiftMap_congr p (X x) hx',
        residueLiftMap_congr p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [hZOneCondition, hZ', Function.update_of_ne hα, if_neg hα, residueLiftMap_congr p (X (pos α)) hp']
  have hf₂ : ∀ α, determinedBy (fun o => (Z₂ α o, Z' α o)) (fun o (γ : S α) => X γ o) := by
    intro α o o' h
    by_cases hα : α = α₀
    · subst hα
      have hx' : X x o = X x o' := hsub _ x hxS h
      have hy' : X y o = X y o' := hsub _ y hyS h
      simp only [hZNondeg3, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, residueLiftMap_congr p (X y) hy', hx']
    · have hp' : X (pos α) o = X (pos α) o' := hsub _ (pos α) (hpS α hα) h
      simp only [hZNondeg3, hZ', Function.update_of_ne hα, if_neg hα, residueLiftMap_congr p (X (pos α)) hp']
  have hDetZOne : ∀ α, determinedBy (Z₁ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₁ α o o' h)
  have hDetZTwo : ∀ α, determinedBy (Z₂ α) (fun o (γ : S α) => X γ o) :=
    fun α o o' h => congrArg Prod.fst (hf₂ α o o' h)
  have hP₁ : mutuallyIndep fun α => pair2 (Z₁ α) (Z' α) := mutuallyIndep_of_disjoint_blocks hX _ S hS hf₁
  have hP₂ : mutuallyIndep fun α => pair2 (Z₂ α) (Z' α) := mutuallyIndep_of_disjoint_blocks hX _ S hS hf₂
  have hxy' : Indep (X x) (X y) :=
    indep_of_disjoint_determinedBy hX (S := {x}) (S' := {y}) (by simp [hxy]) (fun o o' h => hsub _ x (by simp) h)
      (fun o o' h => hsub _ y (by simp) h)
  have hDetZPrime : determinedBy (Z' α₀) (X x) := fun o o' h => by simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, h]
  have hi₁ : ∀ α, Indep (Z₁ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      have h0 : Indep D (X x) := residue_lift_sub_indep w p (nondegenerate_pair_iff.2 ⟨hNondegEach x, hNondegEach y, hxy'⟩) hPrimeDvd
      refine h0.mono ?_ hDetZPrime
      intro o o' h
      simp only [hZOneCondition, Function.update_self]
      exact h
    · refine indep_of_disjoint_determinedBy hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [hZOneCondition, Function.update_of_ne hα]
        exact residueLiftMap_congr p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  have hi₂ : ∀ α, Indep (Z₂ α) (Z' α) := by
    intro α
    by_cases hα : α = α₀
    · subst hα
      refine (hxy'.symm.mono ?_ hDetZPrime)
      intro o o' h
      simp only [hZNondeg3, Function.update_self]
      exact residueLiftMap_congr p _ h
    · refine indep_of_disjoint_determinedBy hX (S := {pos α}) (S' := ∅) (by simp) ?_ ?_
      · intro o o' h
        simp only [hZNondeg3, Function.update_of_ne hα]
        exact residueLiftMap_congr p _ (hsub _ (pos α) (by simp) h)
      · intro o o' _
        simp only [hZ', if_neg hα]
  obtain ⟨B, hB, hBProp⟩ := Uniform2.exists_representative_of_blocks (hNondegEach x)
    (indep_of_disjoint_determinedBy hX (S := {x}) (S' := Finset.univ.erase x)
      (Z' := fun o (γ : (Finset.univ.erase x : Finset ν)) => X γ o) (by simp)
      (fun o o' h => hsub _ x (by simp) h) (fun o o' h => h))
  have htop : B.top w.W = partitionValue w.W (X x) := by
    show w.W.F (PartitionPath.F B.coord3) = w.W.F (PartitionPath.F (Setoid.ker (X x)))
    rw [hB]
  have hZPrimeTopEq : mixRows w.W Z' s = s α₀ • B.top w.W := by
    rw [htop]
    unfold mixRows
    rw [finsetBoxSum_eq_single (Finset.mem_univ α₀) (fun i _ hi => by simp only [hZ', if_neg hi, partitionElement_const, MetricCone.smul_zero2])]
    simp only [hZ', if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte]
    congr 1
    exact partitionElement_eq_of_refines (fun o o' h => congrArg some h) (fun o o' h => Option.some_injective _ h)
  have he : mixRows w.W Z₁ s ⊞₂ s α₀ • B.top w.W = mixRows w.W Z₂ s ⊞₂ s α₀ • B.top w.W := by
    rw [← hZPrimeTopEq, ← ZeroEstimates.Field.Quantitative2.mixRows_pair_eq_box_add (h := w.toLocalExpansionData) Z₁ Z' hP₁ hi₁ s,
      ← ZeroEstimates.Field.Quantitative2.mixRows_pair_eq_box_add (h := w.toLocalExpansionData) Z₂ Z' hP₂ hi₂ s]
    unfold mixRows
    refine DigitPartitions.finsetBoxSum_congr fun j _ => ?_
    by_cases hj : j = α₀
    · subst hj
      congr 1
      refine partitionElement_eq_of_refines ?_ ?_
      · intro o o' h
        simp only [hZOneCondition, hZNondeg3, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, residueLiftMap_congr p (X x) h2, h1]
      · intro o o' h
        simp only [hZOneCondition, hZNondeg3, hZ', Function.update_self, if_pos rfl, eq_self_iff_true, if_true, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h ⊢
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, h2⟩
        simp only [hD, residueLiftMap_congr p (X x) h2] at h1
        exact sub_right_inj.1 h1
    · simp only [hZOneCondition, hZNondeg3, Function.update_of_ne hj]
  have hR : stageResidueMixture w p X (Function.update pos α₀ y) s = (w.stageFactor p).nu2 (mixRows w.W Z₂ s) := by
    unfold stageResidueMixture
    congr 2
    funext α
    by_cases hα : α = α₀
    · subst hα
      rw [hcg _ _ (Function.update_self _ y pos)]
      simp only [hZNondeg3, Function.update_self]
    · rw [hcg _ _ (Function.update_of_ne hα y pos)]
      simp only [hZNondeg3, Function.update_of_ne hα]
  rw [hR]
  rcases eq_or_ne (s α₀) 0 with hs0 | hs0
  · have h12 : mixRows w.W Z₁ s = mixRows w.W Z₂ s := by
      unfold mixRows
      refine DigitPartitions.finsetBoxSum_congr fun j _ => ?_
      by_cases hj : j = α₀
      · subst hj
        rw [hs0, MetricCone.zero_smul2, MetricCone.zero_smul2]
      · simp only [hZOneCondition, hZNondeg3, Function.update_of_ne hj]
    rw [h12]
  have hBOther : ∀ γ, γ ≠ x → B.isLocalOffBlock (X γ) := by
    intro γ hγ
    refine ⟨(hNondegEach γ).1, le_trans hBProp.2 (ker_le_of_refines ?_)⟩
    exact fun o o' h => hsub _ γ (by simp [hγ]) h
  have hBPartOther : ∀ γ, γ ≠ x → B.IsAdapted w.W (partitionValue w.W (residueLiftMap p (X γ))) := by
    intro γ hγ
    have hf : determinedBy (residueLiftMap p (X γ)) (X γ) := fun o o' h => residueLiftMap_congr p _ h
    have hl : Loc (residueLiftMap p (X γ)) := loc_of_depends_on (hNondegEach γ).1 hf
    exact Invariant2.agreeOff (partitionElement_fixedByStabilizer hl) ⟨hl, le_trans (hBOther γ hγ).2 (ker_le_of_refines hf)⟩
  have hcone : IsBoxCone {u : w.W.M.F | B.IsAdapted w.W u} := (SignedDigitExpansion.isCone_and_isClosed_adapted B).1
  have hkx : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (mixRows w.W Z₂ s) := by
    refine SignedDigitExpansion.cancelsOnSteps_of_adapted ?_
    show coneSum Finset.univ (fun j => s j • partitionValue w.W (Z₂ j)) ∈ {u : w.W.M.F | B.IsAdapted w.W u}
    refine hcone.coneSum fun j _ => hcone.smul _ _ ?_
    by_cases hj : j = α₀
    · subst hj
      simp only [hZNondeg3, Function.update_self]
      exact hBPartOther y (Ne.symm hxy)
    · simp only [hZNondeg3, Function.update_of_ne hj]
      exact hBPartOther (pos j) (hpx j hj)
  have hkp : ∀ γ, Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ = x
    · subst hγ
      exact SignedDigitExpansion.cancelsOnSteps_of_on (on_of_fixed hB (Λ.fix _ _ (hNondegEach _)))
    · exact SignedDigitExpansion.cancelsOnSteps_of_adapted (Invariant2.agreeOff (Λ.fix γ (X γ) (hNondegEach γ)) (hBOther γ hγ))
  have hModelProp : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (Λ.point2 X) := by
    have hZeroProp : Filtration2.CancelsOnSteps (B.top w.W) (B.neg2 w.W) (0 : w.W.M.F) := SignedDigitExpansion.cancelsOnSteps_of_adapted hcone.zero
    show Filtration2.CancelsOnSteps _ _ (coneSum Finset.univ fun γ => Λ.part γ (X γ))
    unfold coneSum
    generalize (Finset.univ : Finset ν).toList = l
    induction l with
    | nil => exact hZeroProp
    | cons a l ih => exact cancelsOnSteps_add w.toLocalExpansionData B (hkp a) ih
  have hModelFirstMomentZero : (Λ.point2 X).mean2 = 0 :=
    InFixedPolar.mean2 (foldr_inFixedPolar (h := w.toLocalExpansionData) (fun γ => Λ.part γ (X γ)) (fun γ => Λ.outputNode γ (X γ) (hNondegEach γ))
      (Finset.univ : Finset ν).toList)
  obtain ⟨hLeftProp, hRightProp2⟩ := smul_isOpposite_cancels w.toLocalExpansionData B hs0 hkx
  have hRightProp := (smul_isOpposite_cancels w.toLocalExpansionData B hs0 hModelProp).2
  have hx : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData (mixRows w.W Z₁ s) :=
    ZeroEstimates.Field.Quantitative2.mixRows_mem_adapted_path_range Z₁ (mutuallyIndep_of_disjoint_blocks hX Z₁ S hS hDetZOne) s
  have hx' : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData (mixRows w.W Z₂ s) :=
    ZeroEstimates.Field.Quantitative2.mixRows_mem_adapted_path_range Z₂ (mutuallyIndep_of_disjoint_blocks hX Z₂ S hS hDetZTwo) s
  have hT : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData (s α₀ • B.top w.W) := by
    rw [htop]
    exact (ZeroEstimates.Field.Quantitative2.partition_element_output (hNondegEach x).1).smul _
  have hT' : ZeroEstimates.Field.Quantitative2.InAdaptedPathRange w.toLocalExpansionData (s α₀ • B.neg2 w.W) := (ZeroEstimates.Field.Quantitative2.block_neg_output B).smul _
  exact ZeroEstimates.Field.Quantitative2.stage_bilin_mono p hx hx' hT hT' hLeftProp he hRightProp2 hRightProp hModelFirstMomentZero

end ZeroEstimates.Field.Quantitative2.LowerBound.SwapComparison
