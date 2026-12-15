/- Reading edition
Identifies a support fibre limit over integer nodes with fibre interpolation at zero, and
states an estimate for digit lifts modulo prime powers under size and entropy hypotheses.
-/

module
public import P.AuxiliaryBounds.I.InjectiveBranchSampleConstruction
public import P.AuxiliaryBounds.S.ShiftedDigitPartitionEncoding
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

section Branching
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

open Classical in
theorem supportFiberLimit_image_eq_fibreInterp {k : ℕ} (nd : Fin k → OnePoint K) (c : Fin k → ℤ) (hnd : ∀ j, nd j = ((c j : K) : OnePoint K))
    (z : Fin k → M.F) :
    supportFiberLimit p (Finset.univ.image nd) (fun v => if h : ∃ j, nd j = v then z h.choose else 0)
      ((0 : K) : OnePoint K) = hDataZ p c z 0 := by
  obtain rfl : nd = fun j => ((c j : K) : OnePoint K) := funext hnd
  unfold hDataZ
  rw [Int.cast_zero]

end Branching

variable {Y N' H' k : ℕ} {G : Subgroup RenamingGroup} [Fintype G]

theorem prime_power_lift_estimate (w : Setup2) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (Ê : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)) {t e : ℝ} (hY : 2 ≤ Y) (hN : 2 ≤ N') (hHPos3 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < (1 / 2 + e.toNNReal : ℝ≥0)) (hθ₁ : (1 / 2 + e.toNNReal : ℝ≥0) ≤ 1)
    (x : Fin k → (Bool × Fin H') × G)
    (hGrowth19 : (branchMatrixData (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hHPos3 hk ht hθ hθ₁ x).Good P) :
    (branchMatrixData (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hHPos3 hk ht hθ hθ₁ x).branchAverage P (w.A.res P)
        (w.coneSum2 P n ![om, om] Ê) =
      (w.core P).shiftIncrement (((k : ℝ) * t).toNNReal⁻¹ •
        (sampledProjectiveLimit (P : ℕ) (orbitPoint5 (P : ℕ) Y H' G)
          (orbitFieldElement (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (sourceDigitIndices Y N') G) (ensureInjectiveSample Y H' hk x)).eval2
          ((0 : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ)))) := by
  set D := branchMatrixData (G := G) w.A Y N' H' t (1 / 2 + e.toNNReal) hY hN hHPos3 hk ht hθ hθ₁ x with hD
  set x' := ensureInjectiveSample Y H' hk x with hx'
  set c : Fin k → ℤ := fun j => Branching.branchSpace Y H' (x' j).1 with hc
  have hMatrix : ∀ j, D.mappedLift j = !![1, -(c j); 0, 1] := fun j => rfl
  have hAction : ∀ j, D.branchSpace P j = (((c j : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
    intro j
    simp [ModularBranchData.branchSpace, hMatrix]
  have hImage : ∀ j, orbitPoint5 (P : ℕ) Y H' G (x' j) = (((c j : ℤ) : PrimeFieldClosure (P : ℕ)) : OnePoint (PrimeFieldClosure (P : ℕ))) := by
    intro j
    simp [orbitPoint5, embed2, hc]
  have hinj : Function.Injective fun j => ((c j : ℤ) : AlgebraicClosure (ZMod (P : ℕ))) := by
    intro a b hab
    apply hGrowth19.1
    exact (hAction a).trans ((congrArg _ hab).trans (hAction b).symm)
  have hu : w.coneSum2 P n ![om, om] Ê = (w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n om (Ê 0)) ⊞₂
      (w.core P).shiftIncrement (layeredDigitSum (w.sys P h7) n om (Ê 1)) := by
    simp only [Setup2.coneSum2, DigitPartitions.finsetBoxSum_split_pair, Setup2.cone2, dif_pos h7, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
  have hThetaRealPos : (0 : ℝ) < ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ) := NNReal.coe_pos.2 hθ
  have hFEq : ∀ j, (w.A.res P).F (D.secondPath j) =
      (1 / 2 + e.toNNReal) • (((x' j).2 : RenamingGroup) • indexElement (w.A.res P) (sourceDigitIndices Y N')) := by
    intro j
    show (w.A.res P).F (((PartitionPath.negStep ⊤ (sourceDigitIndices Y N')).scale_transfer_props ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).move
      ((x' j).2 : RenamingGroup).1) = _
    obtain ⟨I, hI⟩ := negStep_top_adapted (sourceDigitIndices Y N')
    have hps : ((PartitionPath.negStep ⊤ (sourceDigitIndices Y N')).scale_transfer_props ((1 / 2 + e.toNNReal : ℝ≥0) : ℝ)).IsAdapted2 := ⟨I, hI.scale_transfer_props hThetaRealPos⟩
    rw [← EquivariantModel.actOn_embed _ _ hps, EquivariantModel.scale _ _ _ hθ.ne' ⟨I, hI⟩, EquivariantModel.actOn_smul,
      EquivariantModel.smul_eq_actOn]
    rfl
  have hFamilyEq : (fun j => t.toNNReal • ((w.coneSum2 P n ![om, om] Ê ⊞₂ (w.A.res P).F (D.scaledPartitionFamily j)) ⊞₂
      (w.A.res P).F (D.secondPath j))) = fun j => (w.core P).shiftIncrement
        (orbitFieldElement (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (sourceDigitIndices Y N') G (x' j)) := by
    funext j
    rw [hFEq j, hu]
    simp only [orbitFieldElement, digitPairSum, Core.shift_increment_smul, Core.shift_increment_box, Core.shift_increment_renaming_smul2, shift_increment_index_element2,
      Core.pushforward_partition_element (w.core P) (loc_shiftedDigitCombination _ _ _)]
    rfl
  unfold ModularBranchData.branchAverage sampledProjectiveLimit
  rw [generic_fiber_projective_limit, Core.shift_increment_smul]
  congr 1
  refine (supportFiberLimit_image_eq_fibreInterp (P : ℕ) (D.branchSpace P) c hAction (fun j => t.toNNReal • ((w.coneSum2 P n ![om, om] Ê ⊞₂
    (w.A.res P).F (D.scaledPartitionFamily j)) ⊞₂ (w.A.res P).F (D.secondPath j)))).trans ?_
  refine Eq.trans ?_ (congrArg (w.core P).shiftIncrement (supportFiberLimit_image_eq_fibreInterp (P : ℕ) (fun j => orbitPoint5 (P : ℕ) Y H' G (x' j)) c hImage
    fun j => orbitFieldElement (w.sys P h7) n om (Ê 0) (Ê 1) t e Y N' H' (sourceDigitIndices Y N') G (x' j))).symm
  rw [shift_increment_fibre_interp_int (w.core P) c hinj]
  exact congrArg (fun z => hDataZ (P : ℕ) c z 0) hFamilyEq

end ZeroEstimates
