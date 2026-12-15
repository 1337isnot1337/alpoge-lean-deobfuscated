/- Reading edition
Shows that fixed-by and polar properties are preserved by finite box sums. It also proves
that pairing with a mix of paired rows is at most pairing with the mix of the original
rows.
-/

module
public import P.AuxiliaryBounds.S.SphereCapOppositeCancellation
public import P.AuxiliaryBounds.P.PathApproximationScalingBounds
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.M.MixedRowSumsAndSquaredDistance
public import P.AuxiliaryBounds.I.IndependentPartitionPairingMonotonicity
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.AuxiliaryBounds.M.MutualIndependenceOfJoinedFamilies
public import P.AuxiliaryBounds.N.NondegenerateCoordinateIndependence
public import P.AuxiliaryBounds.F.FixedProjectionDistanceBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.CoordinateIndependence
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem fixedBy_finsetBoxSum {Δ : Type} {Z : SampleDomain → Δ} {σ : Type} (s : Finset σ) {u : σ → w.W.M.F}
    (h0 : PrimeCoordinates.Invariant2 Z (0 : w.W.M.F)) (hu : ∀ i ∈ s, PrimeCoordinates.Invariant2 Z (u i)) :
    PrimeCoordinates.Invariant2 Z (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, PrimeCoordinates.Invariant2 Z (u i)) →
      PrimeCoordinates.Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact TowerApproximation.fixed_box (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem inFixedPolar_finsetBoxSum2 {σ : Type} (s : Finset σ) {u : σ → w.W.M.F} (h0 : InFixedPolar (0 : w.W.M.F))
    (hu : ∀ i ∈ s, InFixedPolar (u i)) : InFixedPolar (coneSum s u) := by
  unfold coneSum
  have key : ∀ l : List σ, (∀ i ∈ l, InFixedPolar (u i)) → InFixedPolar ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (Ext.polar_weighted_box w.toExt).2.1 _ _ (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

end ZeroEstimates.Field.Quantitative2.CoordinateIndependence

namespace ZeroEstimates.Field.Quantitative2.MixRowsPairing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem pairing_mixRows_pair_le (p : Place2 L) {Γ₁ : Type} {W₁ : SampleDomain → Γ₁} (hW₁ : Loc W₁) {κ : Type} [Fintype κ]
    [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)] {V : ∀ α, SampleDomain → Θ α} (hV : Uniform2 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) {Λ : w.W.M.F} (hΛ : InFixedPolar Λ) (hFixed44 : PrimeCoordinates.Invariant2 W₁ Λ)
    {Γ : κ → Type} {E : ∀ α, SampleDomain → Γ α} (hE : ∀ α, determinedBy (E α) W₁) (hIndep46 : mutuallyIndep E) (s : κ → ℝ≥0) :
    (w.stageFactor p).b Λ ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W (fun α => pair2 (E α) (V α)) s)) ≤
      (w.stageFactor p).b Λ ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W E s)) := by
  classical
  have hK : ∃ c : L, c ≠ 0 ∧ c ≠ 1 := ⟨2, two_ne_zero, by norm_num⟩
  set Z' := CoordinateIndependence.sumElimFamily E V with hZ'
  have hFamilySpec : mutuallyIndep Z' := CoordinateIndependence.mutuallyIndep_sumElim hV hVW hE hIndep46
  have hEachLoc : ∀ j, Loc (Z' j) := hFamilySpec.1
  set rowWeights : Finset κ → κ ⊕ κ → ℝ≥0 := fun S => Sum.elim s fun α => if α ∈ S then s α else 0 with htS
  have hMixRowsUniv : ZeroEstimates.mixRows w.W (fun α => pair2 (E α) (V α)) s = ZeroEstimates.mixRows w.W Z' (rowWeights Finset.univ) := by
    have hα : ∀ α, s α • partitionValue w.W (pair2 (E α) (V α)) =
        ZeroEstimates.mixRows w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) := by
      intro α
      rw [ZeroEstimates.mix_rows_smul]
      have h := ZeroEstimates.partition_pair_eq_mixRows w.W hFamilySpec hEachLoc (i := Sum.inl α) (j := Sum.inr α) Sum.inl_ne_inr
      rw [← h]
      rfl
    unfold ZeroEstimates.mixRows
    rw [show (fun α => s α • partitionValue w.W (pair2 (E α) (V α))) = fun α =>
        ZeroEstimates.mixRows w.W Z' (s α • (Pi.single (Sum.inl α) 1 + Pi.single (Sum.inr α) 1)) from funext hα]
    rw [ZeroEstimates.finsetBoxSum_mixRows_eq w.W hK hFamilySpec hEachLoc]
    unfold ZeroEstimates.mixRows
    congr 2
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  have hMixRowsEmpty : ZeroEstimates.mixRows w.W E s = ZeroEstimates.mixRows w.W Z' (rowWeights ∅) := by
    have hα : ∀ α, s α • partitionValue w.W (E α) = ZeroEstimates.mixRows w.W Z' (Pi.single (Sum.inl α) (s α)) := by
      intro α
      rw [ZeroEstimates.mix_rows_single]
      rfl
    conv_lhs => unfold ZeroEstimates.mixRows
    rw [show (fun α => s α • partitionValue w.W (E α)) = fun α => ZeroEstimates.mixRows w.W Z' (Pi.single (Sum.inl α) (s α)) from
      funext hα]
    rw [ZeroEstimates.finsetBoxSum_mixRows_eq w.W hK hFamilySpec hEachLoc]
    congr 1
    funext j
    rcases j with β | β <;> simp [htS, Finset.sum_apply, Pi.single_apply]
  rw [hMixRowsUniv, hMixRowsEmpty]
  have hF0 : ∀ {Δ : Type} (jointVar : SampleDomain → Δ), determinedBy W₁ jointVar → PrimeCoordinates.Invariant2 jointVar (0 : w.W.M.F) := by
    intro Δ jointVar hW
    have h := TowerApproximation.fixed_smul (Invariant2.mono (partitionElement_fixedByStabilizer (W := w.W) hW₁) hW) (0 : ℝ≥0)
    rwa [MetricCone.zero_smul'] at h
  have hZeroSpec : InFixedPolar (0 : w.W.M.F) := by
    have h := (polar_partitionElement (W := w.W) hW₁).smul (0 : ℝ≥0)
    rwa [MetricCone.zero_smul'] at h
  have key : ∀ S : Finset κ, (w.stageFactor p).b Λ ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W Z' (rowWeights S))) ≤
      (w.stageFactor p).b Λ ((w.stageFactor p).nu2 (ZeroEstimates.mixRows w.W Z' (rowWeights ∅))) := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact le_rfl
    | insert a S ha ih =>
      refine le_trans ?_ ih
      have hsplit : rowWeights (insert a S) = rowWeights S + Pi.single (Sum.inr a) (s a) := by
        funext j
        rcases j with β | β
        · simp [htS, Pi.single_apply]
        · by_cases hβ : β = a
          · subst hβ
            simp [htS, ha]
          · simp [htS, hβ, Pi.single_apply]
      rw [hsplit, ZeroEstimates.mix_rows_add w.W hK hFamilySpec hEachLoc, ZeroEstimates.mix_rows_single]
      set jointVar : SampleDomain → Γ₁ × (∀ β : {β : κ // β ≠ a}, Θ β.1) := pair2 W₁ fun o β => V β.1 o with hPower
      have hW : determinedBy W₁ jointVar := fun o o' h => congrArg Prod.fst h
      have hind : Indep (V a) jointVar := CoordinateIndependence.indep_component_pair_complement hV hVW a
      have hMixRowsAux : PrimeCoordinates.Invariant2 jointVar (ZeroEstimates.mixRows w.W Z' (rowWeights S)) := by
        unfold ZeroEstimates.mixRows
        refine CoordinateIndependence.fixedBy_finsetBoxSum w _ (hF0 jointVar hW) ?_
        intro j _
        rcases j with α | β
        · exact TowerApproximation.fixed_smul (Invariant2.mono (partitionElement_fixedByStabilizer (W := w.W) (hEachLoc (Sum.inl α)))
            fun o o' h => hE α o o' (congrArg Prod.fst h)) _
        · by_cases hβ : β ∈ S
          · have hBetaNeA : β ≠ a := fun h => ha (h ▸ hβ)
            exact TowerApproximation.fixed_smul (Invariant2.mono (partitionElement_fixedByStabilizer (W := w.W) (hEachLoc (Sum.inr β)))
              fun o o' h => congrFun (congrArg Prod.snd h) ⟨β, hBetaNeA⟩) _
          · have h0 : rowWeights S (Sum.inr β) = 0 := by simp [htS, hβ]
            rw [h0, MetricCone.zero_smul']
            exact hF0 jointVar hW
      have hMixRowsSpec : InFixedPolar (ZeroEstimates.mixRows w.W Z' (rowWeights S)) := by
        unfold ZeroEstimates.mixRows
        exact CoordinateIndependence.inFixedPolar_finsetBoxSum2 w _ hZeroSpec fun j _ => (polar_partitionElement (W := w.W) (hEachLoc j)).smul _
      exact pairing_add_indep_partition_le (adapted_path_distance_identity w.toLocalExpansionData) p (CoordinateIndependence.nondegenerate_eval hV a) hind hMixRowsAux hMixRowsSpec
        (Invariant2.mono hFixed44 hW) hΛ (s a)
  exact key Finset.univ

end ZeroEstimates.Field.Quantitative2.MixRowsPairing
