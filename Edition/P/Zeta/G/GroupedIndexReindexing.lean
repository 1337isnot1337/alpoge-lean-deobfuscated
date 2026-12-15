/- Reading edition
Gives reindexing equivalences for grouped indices and shows stacks and reweighting commute
with them, so lift bounds per group element combine into one bound.
-/

module
public import P.Zeta.G.GroupedDigitShift
import P.Zeta.A.ActionComparisonCalculus
import P.Zeta.R.ReweightAlgebra
import P.Zeta.I.IndependentSumGram
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart2
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.CoreAssembly2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

private def indexEquiv4 (G : Type) (κ m : ℕ) : G × CoordIndex2 κ m ≃ GroupedIndex G κ m where
  toFun p := ((p.1, p.2.1), p.2.2)
  invFun α := (α.1.1, (α.1.2, α.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def digitEquiv (G : Type) (κ m N₁ : ℕ) : (GroupedIndex G κ m → ZMod N₁) ≃ (G → CoordIndex2 κ m → ZMod N₁) where
  toFun D g β := D ((g, β.1), β.2)
  invFun F α := F α.1.1 (α.1.2, α.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem stack_reweight_eq {w : ZeroEstimates.Setup2} {G Γ : Type} [Fintype G] [DecidableEq G] [Fintype Γ] (lam : ℝ≥0)
    (u : StructuralData w Γ) (A : SampleDomain → G → Γ) (hA : Uniform2 A) :
    (StructuralData.stack fun _ : G => TransferCertificate.reweight lam id u).Y A =
      (TransferCertificate.add (StructuralData.scaledPartitionFamily lam) (StructuralData.stack fun _ : G => u)).Y A := by
  set Z : G → SampleDomain → Γ := fun g o => A o g with blockMatrix
  obtain ⟨hZNondegenerate, hModel13⟩ := nondegenerate_family_iff.1 (show Uniform2 fun o g => Z g o from hA)
  have hI : Indep (fun ω g => Z g ω) (fun _ : SampleDomain => ()) := FiniteProbability.indep_const_unit (Loc.stack hModel13.1)
  have hC : ∀ g, IsBoxCone (stabilizerSlice w.A (Z g)) := fun g => tangent_realization_stabilizer_slice w.A (Z g)
  have hN : ∀ g, ∀ y ∈ stabilizerSlice w.A (Z g), InFixedPolar y ∧ Invariant2 (Z g) y := fun g y hy => ⟨polar_of_firstMoment_eq_zero hy.2, hy.1⟩
  have hu : ∀ g, u.Y (Z g) ∈ stabilizerSlice w.A (Z g) := fun g => ⟨u.fix _ (hZNondegenerate g), u.mean _ (hZNondegenerate g)⟩
  have hp : ∀ g, (StructuralData.scaledPartitionFamily (w := w) lam).Y (Z g) ∈ stabilizerSlice w.A (Z g) := fun g =>
    ⟨(StructuralData.scaledPartitionFamily lam).fix _ (hZNondegenerate g), (StructuralData.scaledPartitionFamily lam).mean _ (hZNondegenerate g)⟩
  have hr := (indep_sum_with_extra_factor (W := w.A.toEquivariantModel) hModel13 hI hC hN hu hp (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)
    (PrimePowerApproximation.IndependentSums.fixedByStabilizer_zero (w := w) _)).2.2.2
  have hF : coneSum Finset.univ (fun g => lam • partitionValue w.A.toEquivariantModel (Z g)) =
      lam • partitionValue w.A.toEquivariantModel (fun ω g => Z g ω) := by
    rw [← mix_rows_one_eq_partition_element w.A.toEquivariantModel hModel13 hModel13.1, ZeroEstimates.mixRows, ZeroEstimates.smul_box_sum]
    simp only [Pi.one_apply, one_smul]
  show (coneSum Finset.univ fun g => u.Y (Z g) ⊞₂ lam • partitionValue w.A.toEquivariantModel fun o => id (Z g o)) =
    lam • partitionValue w.A.toEquivariantModel A ⊞₂ coneSum Finset.univ fun g => u.Y (Z g)
  have hr' : (coneSum Finset.univ fun g => u.Y (Z g) ⊞₂ lam • partitionValue w.A.toEquivariantModel fun o => id (Z g o)) =
      coneSum Finset.univ (fun g => u.Y (Z g)) ⊞₂ coneSum Finset.univ (fun g => lam • partitionValue w.A.toEquivariantModel (Z g)) :=
    hr.symm
  rw [hr', hF, box_comm]

private theorem comap_stack_smul_eq {w : ZeroEstimates.Setup2} {G : Type} [Fintype G] [DecidableEq G] {κ m N₁ : ℕ} [NeZero N₁]
    (y : GroupedIndex G κ m → StructuralData w (ZMod N₁)) (a : ℝ≥0) (X : SampleDomain → GroupedIndex G κ m → ZMod N₁) (hX : Uniform2 X) :
    (TransferCertificate.comap2 (digitEquiv G κ m N₁) (TransferCertificate.uniform_fibers_equiv _)
        (StructuralData.stack fun g : G => StructuralData.smul a (StructuralData.stack fun β : CoordIndex2 κ m => y ((g, β.1), β.2)))).Y X =
      (StructuralData.smul a (StructuralData.stack y)).Y X := by
  set V : GroupedIndex G κ m → SampleDomain → ZMod N₁ := fun α o => X o α with hVDef
  obtain ⟨hV, hModel13⟩ := nondegenerate_family_iff.1 (show Uniform2 fun o α => V α o from hX)
  obtain ⟨𝒦, hK, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hModel13 (x := fun α => (y α).Y (V α))
    (fun α => ⟨polar_of_firstMoment_eq_zero ((y α).mean _ (hV α)), (y α).fix _ (hV α)⟩)
  show (coneSum Finset.univ fun g => a • coneSum Finset.univ fun β : CoordIndex2 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2))) =
    a • coneSum Finset.univ fun α => (y α).Y (V α)
  have e1 : coneSum Finset.univ (fun α => (y α).Y (V α)) =
      coneSum Finset.univ fun g : G => coneSum Finset.univ fun β : CoordIndex2 κ m => (y ((g, β.1), β.2)).Y (V ((g, β.1), β.2)) := by
    rw [hK.finsetBoxSum_embedding (indexEquiv4 G κ m).toEmbedding (fun α => hmem α)
      (fun α hα => absurd ⟨(indexEquiv4 G κ m).symm α, (indexEquiv4 G κ m).apply_symm_apply α⟩ hα)]
    exact hK.finsetBoxSum_prod (fun q => hmem _)
  rw [e1, AuxiliaryTheory.PrimeCoordinates.smul_box_sum]

theorem le_of_forall_group {w : ZeroEstimates.Setup2} {G : Type} [Fintype G] [DecidableEq G] [Nonempty G] {κ m N N₁ : ℕ}
    [NeZero N] [NeZero N₁] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (u : StructuralData w (weightedSimplex 𝓔 N))
    (y : GroupedIndex G κ m → StructuralData w (ZMod N₁)) (a lam : ℝ≥0) (δ : ℝ)
    (h : ∀ g : G, Le (residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) u
      (StructuralData.smul a (StructuralData.stack fun β : CoordIndex2 κ m => y ((g, β.1), β.2))) δ) :
    Le (shiftedTable 𝓔 N N₁) (StructuralData.stack fun _ : G => TransferCertificate.reweight lam id u)
      (TransferCertificate.add (StructuralData.scaledPartitionFamily lam) (StructuralData.smul a (StructuralData.stack y))) (√(Fintype.card G) * δ) := by
  classical
  have hpi := TransferCertificate.le_stack (act := fun _ : G => residualShiftAct (𝓔 := 𝓔) (N₁ := N₁)) (F := fun _ : G => u)
    (G := fun g => StructuralData.smul a (StructuralData.stack fun β : CoordIndex2 κ m => y ((g, β.1), β.2))) (δ := fun _ => δ) h
  have hc0 := TransferCertificate.le_comap_right hpi (TransferCertificate.uniform_fibers_equiv (digitEquiv G κ m N₁))
  have hc : Le (shiftedTable 𝓔 N N₁) (StructuralData.stack fun _ : G => u)
      (TransferCertificate.comap2 (digitEquiv G κ m N₁) (TransferCertificate.uniform_fibers_equiv _)
        (StructuralData.stack fun g : G => StructuralData.smul a (StructuralData.stack fun β : CoordIndex2 κ m => y ((g, β.1), β.2))))
      (√(∑ _ : G, δ ^ 2)) := hc0
  have hn : TransferCertificate.ControlledApprox (TransferCertificate.comap2 (digitEquiv G κ m N₁) (TransferCertificate.uniform_fibers_equiv _)
        (StructuralData.stack fun g : G => StructuralData.smul a (StructuralData.stack fun β : CoordIndex2 κ m => y ((g, β.1), β.2))))
      (StructuralData.smul a (StructuralData.stack y)) 0 := fun X hX => by rw [comap_stack_smul_eq y a X hX, dist_self]
  have hc' := TransferCertificate.le_of_close_right hc hn
  have hb : ∀ d, Function.Bijective fun x => shiftedTable 𝓔 N N₁ x d := hc.1
  have hp := TransferCertificate.le_reweight_zero (w := w) hb lam id id (fun d x => shiftedTable 𝓔 N N₁ x d) (fun d => (hb d).1)
    (fun _ _ => rfl)
  have hp' : Le (shiftedTable 𝓔 N N₁) (StructuralData.scaledPartitionFamily (w := w) (Γ := G → weightedSimplex 𝓔 N) lam)
      (StructuralData.scaledPartitionFamily (w := w) (Γ := GroupedIndex G κ m → ZMod N₁) lam) 0 := by
    rw [ReweightAlgebra.normFamily_eq_reweight_top lam, ReweightAlgebra.normFamily_eq_reweight_top lam]
    exact hp
  have ha := TransferCertificate.add_le_two_pow hp' hc'
  have hn2 : TransferCertificate.ControlledApprox (TransferCertificate.add (StructuralData.scaledPartitionFamily lam) (StructuralData.stack fun _ : G => u))
      (StructuralData.stack fun _ : G => TransferCertificate.reweight lam id u) 0 := fun A hA => by rw [stack_reweight_eq lam u A hA, dist_self]
  have hl := TransferCertificate.le_of_close_left ha hn2
  refine ⟨hl.1, fun A X hAX => ?_⟩
  have hd := hl.2 A X hAX
  obtain ⟨hA, -, -⟩ := nondegenerate_pair_iff.1 (show Uniform2 (pair2 A X) from hAX)
  obtain ⟨hA', hAIndep⟩ := nondegenerate_family_iff.1 (show Uniform2 fun o g => A o g from hA)
  obtain ⟨groupElem⟩ := ‹Nonempty G›
  obtain ⟨E, hE, hEIndep⟩ := exists_nondegenerate_indep (CoordIndex2 κ m → ZMod N₁) (hAIndep.1 groupElem)
  have h0 := (h groupElem).2 (fun o => A o groupElem) E (nondegenerate_pair_iff.2 ⟨hA' groupElem, hE, hEIndep.symm⟩)
  have hδ : 0 ≤ δ := dist_nonneg.trans h0
  refine hd.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ]
  ring

end CoreAssembly2

end ZetaTheory.BlockIndex3
