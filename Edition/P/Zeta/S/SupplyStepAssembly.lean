/- Reading edition
Builds row-restriction equivalences, balanced subtraction maps and a combined layer
family, then shows the sheared sum of scaled stacked families is controlled by c times the
root-sum-square of errors.
-/

module

public import P.Zeta.T.TieredSupplyProfiles
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.C.ControlledApproximationStability
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.ZeroEstimates.S.SparseConeSumsAndModularIndependence
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.PrimeCoordinates.F.FixedPointProjectionStabilizer
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

def up {κ m k : ℕ} (hkm2 : k ≤ m) (β : CoordIndex2 κ k) : CoordIndex2 κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ hkm2)⟩)

section Helpers

variable {w : ZeroEstimates.Setup2} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def restrictCoordIndex (α : CoordIndex2 κ m) (h : (α.2 : ℕ) ≤ k) : CoordIndex2 κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem up_injective (hkm2 : k ≤ m) : Function.Injective (up (κ := κ) hkm2) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def lowRowsEquiv (hkm2 : k ≤ m) : {α : CoordIndex2 κ m // (α.2 : ℕ) ≤ k} ≃ CoordIndex2 κ k where
  toFun a := restrictCoordIndex a.1 a.2
  invFun β := ⟨up hkm2 β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem nondegenerate_restrict_coords (hkm2 : k ≤ m) {R : SampleDomain → (CoordIndex2 κ m → ZMod q')} (hR : Uniform2 R) :
    Uniform2 fun o β => R o (up hkm2 β) := by
  have h := nondegenerate_comp_equiv hR ((Equiv.piEquivPiSubtypeProd (fun α : CoordIndex2 κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (lowRowsEquiv hkm2) (Equiv.refl _)) (Equiv.refl _)))
  exact nondegenerate_fst_of_pair (E' := fun o (a : {α : CoordIndex2 κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def subVal (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem subVal_isBalanced (n m : ℕ) [NeZero n] [NeZero m] : isBalancedMap (subVal n m) := by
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

private def subValEquiv (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem stabilizer_proj_smul2 {Γ : Type} (Z : SampleDomain → Γ) (c : ℝ≥0) (z : w.A.M.F) : stabilizerProj Z (c • z) = c • stabilizerProj Z z := by
  have hp := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 z
  have hp1 : Invariant2 Z (stabilizerProj Z z) := hp.1
  have hp2 : pairing2 z (stabilizerProj Z z) = norm2 (stabilizerProj Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, Invariant2 Z u → pairing2 z u ≤ pairing2 (stabilizerProj Z z) u := fun u hu => hp.2.2.1 u hu
  refine EquivariantIndependence.proj_eq_of_gram_bounds (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 ((stabilizer_fixed_closed_subcone Z).1.smul c _ hp1)
    (fun v hv => ?_) ?_
  · rw [MetricCone.inner_smul_left2, MetricCone.inner_smul_left2]
    exact mul_le_mul_of_nonneg_left (hp3 v hv) (NNReal.coe_nonneg c)
  · rw [MetricCone.normOf_smul, MetricCone.inner_smul_smul, hp2]
    exact le_of_eq (by ring)

private theorem add_assoc_of_indep_fixed {Γ Δ : Type} {L : SampleDomain → Γ} {L' : SampleDomain → Δ} (hIndepL2 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.mean2 = 0) (hxL : Invariant2 L x) (hy : Invariant2 L' y) (hy' : Invariant2 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : InFixedPolar (0 : w.A.M.F) := polar_of_firstMoment_eq_zero (by rw [Filtration2.first_moment_eq_zero2])
  have hXAddZero : InFixedPolar (x ⊞₂ 0) := by rw [box_zero]; exact polar_of_firstMoment_eq_zero hx
  have h := (indep_product_formulas (W := w.A.toEquivariantModel) hIndepL2 (polar_of_firstMoment_eq_zero hx) i0 hXAddZero hxL (PrimeCoordinates.ImportedChain.fixedByStabilizer_zero L) hy hy').2.2
  simpa only [zero_box, box_zero] using h

private def combinedLayer (lam c' : ℝ≥0) (F : CoordIndex2 κ m → StructuralData w (ZMod Q)) (G : CoordIndex2 κ k → StructuralData w (ZMod q'))
    (α : CoordIndex2 κ m) : StructuralData w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    TransferCertificate.add (TransferCertificate.comap2 (subVal Q q') (subVal_isBalanced Q q') (F α))
      (TransferCertificate.add (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced (StructuralData.scaledPartitionFamily lam))
        (TransferCertificate.comap2 Prod.snd TransferCertificate.snd_isBalanced (StructuralData.smul c' (G (restrictCoordIndex α h)))))
  else TransferCertificate.comap2 Prod.fst TransferCertificate.fst_isBalanced (F α)

private theorem combinedLayer_controlled (hkm2 : k ≤ m) (lam c' : ℝ≥0) {F H : CoordIndex2 κ m → StructuralData w (ZMod Q)}
    {G : CoordIndex2 κ k → StructuralData w (ZMod q')} {e : CoordIndex2 κ m → ℝ}
    (affine_height_le_projection_add_const : ∀ (β : CoordIndex2 κ k) (Z : SampleDomain → ZMod Q) (X' : SampleDomain → ZMod q'), Uniform2 (fun o => (Z o, X' o)) →
      dist (stabilizerProj Z (((F (up hkm2 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • partitionValue w.A.toEquivariantModel X')) ((H (up hkm2 β)).Y Z) ≤ e (up hkm2 β))
    (hSupportWindow : ∀ α : CoordIndex2 κ m, k < (α.2 : ℕ) → TransferCertificate.ControlledApprox (F α) (H α) (e α)) (α : CoordIndex2 κ m) :
    TransferCertificate.ControlledApprox (TransferCertificate.push (combinedLayer lam c' F G α)) (H α) (e α) := by
  intro Z hZ
  obtain ⟨X', hX', hIndep52⟩ := exists_nondegenerate_indep (ZMod q') hZ.1
  have hJointNondeg : Uniform2 (pair2 Z X') := nondegenerate_pair_iff.2 ⟨hZ, hX', hIndep52.symm⟩
  rw [TransferCertificate.push_apply_of_nondegenerate_pair _ Z X' hJointNondeg]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : Uniform2 (pair2 (fun o => Z o - ((X' o).val : ZMod Q)) X') := nondegenerate_comp_equiv hJointNondeg (subValEquiv Q q')
    obtain ⟨hLeftNondeg, -, hPairCondition⟩ := nondegenerate_pair_iff.1 hL
    have hValEq14 : (combinedLayer lam c' F G α).Y (pair2 Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (restrictCoordIndex α h)).Y X') ⊞₂
          lam • partitionValue w.A.toEquivariantModel X' := by
      unfold combinedLayer
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • partitionValue w.A.toEquivariantModel X' ⊞₂ c' • (G (restrictCoordIndex α h)).Y X') = _
      rw [box_comm (lam • _) (c' • _)]
      exact (add_assoc_of_indep_fixed hPairCondition ((F α).mean _ hLeftNondeg) ((F α).fix _ hLeftNondeg)
        ((StructuralData.smul c' (G (restrictCoordIndex α h))).fix X' hX') ((StructuralData.scaledPartitionFamily lam).fix X' hX')).symm
    rw [hValEq14]
    exact affine_height_le_projection_add_const (restrictCoordIndex α h) Z X' hJointNondeg
  · have hValEq14 : (combinedLayer lam c' F G α).Y (pair2 Z X') = (F α).Y Z := by
      unfold combinedLayer
      rw [dif_neg h]
      rfl
    rw [hValEq14, EventMeasure.stabilizer_proj_eq_of_fixed2 ((F α).fix Z hZ)]
    exact hSupportWindow α (by omega) Z hZ

private def shiftedFamilyValue (hkm2 : k ≤ m) (F : CoordIndex2 κ m → StructuralData w (ZMod Q)) (X : SampleDomain → CoordIndex2 κ m → ZMod Q)
    (R : SampleDomain → CoordIndex2 κ m → ZMod q') (α : CoordIndex2 κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def shiftTerm (hkm2 : k ≤ m) (lam c' : ℝ≥0) (G : CoordIndex2 κ k → StructuralData w (ZMod q')) (R : SampleDomain → CoordIndex2 κ m → ZMod q')
    (β : CoordIndex2 κ k) : w.A.M.F :=
  lam • partitionValue w.A.toEquivariantModel (fun o => R o (up hkm2 β)) ⊞₂ c' • (G β).Y fun o => R o (up hkm2 β)

private def shiftTermExtended (hkm2 : k ≤ m) (lam c' : ℝ≥0) (G : CoordIndex2 κ k → StructuralData w (ZMod q')) (R : SampleDomain → CoordIndex2 κ m → ZMod q')
    (α : CoordIndex2 κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then shiftTerm hkm2 lam c' G R (restrictCoordIndex α h) else 0

private theorem comap_shear_apply_of_nondegenerate (hkm2 : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : CoordIndex2 κ m → StructuralData w (ZMod Q)) (G : CoordIndex2 κ k → StructuralData w (ZMod q'))
    (X : SampleDomain → CoordIndex2 κ m → ZMod Q) (R : SampleDomain → CoordIndex2 κ m → ZMod q') (hV : Uniform2 fun o α => (X o α, R o α))
    (hU : Uniform2 fun o β => R o (up hkm2 β)) :
    (TransferCertificate.comap2 (subExtensionEquiv (κ := κ) (m := m) (k := k) Q q') (TransferCertificate.uniform_fibers_equiv _)
      (pairFamily2 (StructuralData.smul c (StructuralData.stack F)) (TransferCertificate.add (StructuralData.scaledPartitionFamily a) (StructuralData.smul b (StructuralData.stack G))))).Y
        (pair2 X fun o β => R o (up hkm2 β)) =
      c • (StructuralData.stack (combinedLayer lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨hNondegV, hVFamilyCondition⟩ := (nondegenerate_family_iff (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨hNondegU, hUFamilyCondition⟩ := (nondegenerate_family_iff (E := fun β o => R o (up hkm2 β))).1 hU
  have hC := fun α : CoordIndex2 κ m => tangent_realization_stabilizer_slice w.A (fun o => (X o α, R o α))
  have hRNondeg : ∀ α, Uniform2 fun o => R o α := fun α => nondegenerate_snd_of_pair (hNondegV α)
  have hXNondeg : ∀ α, Uniform2 fun o => X o α := fun α => nondegenerate_fst_of_pair (hNondegV α)
  have hCastEq : ∀ α o, ((((extendByZero15 (m := m) k fun β => (((R o (up hkm2 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold extendByZero15
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((extendByZero15 (m := m) k fun β => (((R o (up hkm2 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = shiftedFamilyValue hkm2 F X R := by
    funext α
    unfold shiftedFamilyValue
    split_ifs with h
    · congr 1; funext o; rw [hCastEq, if_pos h]
    · congr 1; funext o; rw [hCastEq, if_neg h, sub_zero]
  have hMemPairSet : ∀ α, shiftedFamilyValue hkm2 F X R α ∈ stabilizerSlice w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold shiftedFamilyValue
    split_ifs with h
    · have hS : Uniform2 fun o => subVal Q q' (X o α, R o α) :=
        TransferCertificate.nondegenerate_comp_balanced (subVal_isBalanced Q q') _ (hNondegV α)
      exact ⟨Invariant2.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (subVal Q q') h), (F α).mean _ hS⟩
    · exact ⟨Invariant2.mono ((F α).fix _ (hXNondeg α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (hXNondeg α)⟩
  have hPairMem4 : ∀ α, shiftTermExtended hkm2 lam c' G R α ∈ stabilizerSlice w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold shiftTermExtended
    split_ifs with h
    · have hPartitionElementMem : partitionValue w.A.toEquivariantModel (fun o => R o α) ∈ stabilizerSlice w.A (fun o => (X o α, R o α)) :=
        ⟨Invariant2.mono (partitionElement_fixedByStabilizer (hRNondeg α).1) (fun ω ω' h => congrArg Prod.snd h), TransferCertificate.partitionElement_firstMoment_zero _ (hRNondeg α).1⟩
      have hG : (G (restrictCoordIndex α h)).Y (fun o => R o α) ∈ stabilizerSlice w.A (fun o => (X o α, R o α)) :=
        ⟨Invariant2.mono ((G _).fix _ (hRNondeg α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (hRNondeg α)⟩
      exact (hC α).box _ ((hC α).smul lam _ hPartitionElementMem) _ ((hC α).smul c' _ hG)
    · exact ⟨TransferCertificate.zero_fixedByStabilizer2 _, TransferCertificate.zero_firstMoment⟩
  have h1 : coneSum Finset.univ (shiftTerm hkm2 lam c' G R) = coneSum Finset.univ (shiftTermExtended hkm2 lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hVFamilyCondition (x := shiftTermExtended hkm2 lam c' G R)
      fun α => ⟨polar_of_firstMoment_eq_zero (hPairMem4 α).2, (hPairMem4 α).1⟩
    have e1 := boxSum_comp_injective hK (shiftTermExtended hkm2 lam c' G R) hmem (up hkm2) Finset.univ
      fun i _ j _ hij => up_injective hkm2 hij
    have e2 := boxSum_eq_of_extra_zero hK (shiftTermExtended hkm2 lam c' G R) hmem _ Finset.univ (Finset.univ.image (up hkm2)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold shiftTermExtended
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨restrictCoordIndex α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold shiftTermExtended
    rw [dif_pos (show ((up hkm2 β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • partitionValue w.A.toEquivariantModel (fun o β => R o (up hkm2 β)) ⊞₂
      c' • coneSum Finset.univ (fun β => (G β).Y fun o => R o (up hkm2 β)) = coneSum Finset.univ (shiftTerm hkm2 lam c' G R) := by
    have hPartitionElementEq : partitionValue w.A.toEquivariantModel (fun o β => R o (up hkm2 β)) =
        coneSum Finset.univ fun β => partitionValue w.A.toEquivariantModel fun o => R o (up hkm2 β) :=
      (finset_box_sum_partition_eq_joint w.A hUFamilyCondition fun β => (hNondegU β).1).symm
    rw [hPartitionElementEq, PrimeCoordinates.smul_box_sum, PrimeCoordinates.smul_box_sum]
    exact (dist_sq_and_box_sum_of_mutually_indep w.A hUFamilyCondition
      (fun β => (tangent_realization_stabilizer_slice w.A _).smul lam _ ⟨partitionElement_fixedByStabilizer (hNondegU β).1, TransferCertificate.partitionElement_firstMoment_zero _ (hNondegU β).1⟩)
      (fun β => (tangent_realization_stabilizer_slice w.A _).smul c' _ ⟨(G β).fix _ (hNondegU β), (G β).mean _ (hNondegU β)⟩)).2
  have h3 := (dist_sq_and_box_sum_of_mutually_indep w.A hVFamilyCondition hMemPairSet hPairMem4).2
  have h4 : (fun α => shiftedFamilyValue hkm2 F X R α ⊞₂ shiftTermExtended hkm2 lam c' G R α) =
      fun α => (combinedLayer lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold shiftedFamilyValue shiftTermExtended combinedLayer
    split_ifs with h
    · rfl
    · rw [box_zero]; rfl
  show c • coneSum Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((extendByZero15 (m := m) k fun β => (((R o (up hkm2 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • partitionValue w.A.toEquivariantModel (fun o β => R o (up hkm2 β)) ⊞₂
        b • coneSum Finset.univ (fun β => (G β).Y fun o => R o (up hkm2 β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← smul_box, ← smul_box, h2, h1, h3, h4]
  rfl

end Helpers

theorem shearedSum_controlled {w : ZeroEstimates.Setup2} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (hkm2 : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : CoordIndex2 κ m → StructuralData w (ZMod Q)} {G : CoordIndex2 κ k → StructuralData w (ZMod q')} {e : CoordIndex2 κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (affine_height_le_projection_add_const : ∀ (β : CoordIndex2 κ k) (Z : SampleDomain → ZMod Q) (X' : SampleDomain → ZMod q'), Uniform2 (fun o => (Z o, X' o)) →
      dist (stabilizerProj Z (((F (up hkm2 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • partitionValue w.A.toEquivariantModel X')) ((H (up hkm2 β)).Y Z) ≤ e (up hkm2 β))
    (hSupportWindow : ∀ α : CoordIndex2 κ m, k < (α.2 : ℕ) → TransferCertificate.ControlledApprox (F α) (H α) (e α)) :
    TransferCertificate.ControlledApprox (shearedSum2 (StructuralData.smul c (StructuralData.stack F)) (TransferCertificate.add (StructuralData.scaledPartitionFamily a) (StructuralData.smul b (StructuralData.stack G))))
      (StructuralData.smul c (StructuralData.stack H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := TransferCertificate.ControlledApprox.smul c (TransferCertificate.ControlledApprox.stack fun α => combinedLayer_controlled (F := F) (H := H) (G := G) hkm2 lam c' affine_height_le_projection_add_const hSupportWindow α)
  intro X hX
  obtain ⟨R, hR, hIndep52⟩ := exists_nondegenerate_indep (CoordIndex2 κ m → ZMod q') hX.1
  have hXR : Uniform2 (pair2 X R) := nondegenerate_pair_iff.2 ⟨hX, hR, hIndep52.symm⟩
  have hV : Uniform2 fun o α => (X o α, R o α) := nondegenerate_comp_equiv hXR TransferCertificate.piProdEquiv
  have hU := nondegenerate_restrict_coords hkm2 hR
  have hPairNondeg : Uniform2 (pair2 X fun o β => R o (up hkm2 β)) :=
    nondegenerate_pair_iff.2 ⟨hX, hU, Indep.mono hIndep52.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have hValEq14 : (shearedSum2 (StructuralData.smul c (StructuralData.stack F)) (TransferCertificate.add (StructuralData.scaledPartitionFamily a) (StructuralData.smul b (StructuralData.stack G)))).Y X =
      ((StructuralData.stack fun α => TransferCertificate.push (combinedLayer lam c' F G α)).smul c).Y X := by
    show (TransferCertificate.push _).Y X = c • (StructuralData.stack fun α => TransferCertificate.push (combinedLayer lam c' F G α)).Y X
    rw [TransferCertificate.push_apply_of_nondegenerate_pair _ X _ hPairNondeg, comap_shear_apply_of_nondegenerate hkm2 c a b lam c' ha hb F G X R hV hU, stabilizer_proj_smul2,
      ← TransferCertificate.push_comap_stack_comm (combinedLayer lam c' F G) X hX, TransferCertificate.push_apply_of_nondegenerate_pair _ X R hXR]
    rfl
  rw [hValEq14]
  exact hN X hX

end ZetaTheory.BlockIndex3.Supply.SupplyStepAssembly
