/- Reading edition
Computes the cast of the value of −1 − y into another modulus and bounds how much a good
approximant changes under the reflection y ↦ −1 − y.
-/

module

public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.N.NegationInvarianceOfCell
public import P.Zeta.W.WindowReplacementEstimates
public import P.Zeta.B.BoxAssociativityGramBounds
public import P.Zeta.S.ScaleConstantBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.PrimePowerApproximation ZetaTheory.WindowReplacement

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

namespace Reflection

theorem val_neg_one_sub_cast {Q : ℕ} (y : ZMod q) :
    ((((-1 - y).val : ℤ)) : ZMod Q) = (q : ZMod Q) - 1 - (((y.val : ℤ)) : ZMod Q) := by
  have hq : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hm1 : ((-1 : ZMod q)).val = q - 1 := by
    have e : (-1 : ZMod q) = ((q - 1 : ℕ) : ZMod q) := by
      rw [Nat.cast_sub hq, ZMod.natCast_self]
      ring
    rw [e, ZMod.val_cast_of_lt (by omega)]
  have h := ZMod.val_add y (-1 - y)
  rw [show y + (-1 - y) = -1 by ring, hm1] at h
  have hy := ZMod.val_lt y
  have hz := ZMod.val_lt (-1 - y)
  have hsum : (-1 - y).val + y.val + 1 = q := by
    by_cases hs : y.val + (-1 - y).val < q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hc := congrArg (Nat.cast : ℕ → ZMod Q) hsum
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one] at hc
  rw [Int.cast_natCast, Int.cast_natCast]
  linear_combination hc

end Reflection

theorem dist_reflect_le (hT : PrimePowerApproximation.isAdmissible2 sc) {a : ℕ → ℝ → ℝ≥0} {Q : ℕ} [NeZero Q] (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : w.VanishingWeights sc Q a) {ζ : CellStableFamily w sc q a} (hζ : PrimePowerApproximation.CellApproximationBounds ζ)
    {Y : SampleDomain → ZMod q} (hY : Uniform2 Y) :
    dist (ζ.Y fun o => -1 - Y o) (ζ.Y Y) ≤ 2 / sc.T + 100 * sc.e := by
  classical
  have hTNonneg : (0 : ℝ) ≤ sc.T := le_trans (by positivity) hT.1
  have hLogQLeHalfT : Real.log Q ≤ sc.T / 2 := by
    have h1 := ScaleConstantBounds.ten_pow_thousandth_le_T hT
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hTNonneg _
    linarith
  obtain ⟨B, hB, hBIndepY⟩ := exists_nondegenerate_indep (ZMod Q) hY.1
  obtain ⟨hShearYNondeg, hShearYIndep⟩ := Indep.shearMatrix hY hBIndepY.symm fun _ : ZMod Q => Equiv.subLeft (-1 : ZMod q)
  obtain ⟨Y', hYPrimeDef⟩ : ∃ Y' : SampleDomain → ZMod q, Y' = fun o => -1 - Y o := ⟨_, rfl⟩
  have hYPrimeNondeg : Uniform2 Y' := by rw [hYPrimeDef]; exact hShearYNondeg
  have hYPrimeIndepB : Indep Y' B := by rw [hYPrimeDef]; exact hShearYIndep
  obtain ⟨hBPrimeNondeg2, hShearBIndep⟩ := Indep.shearMatrix hB hBIndepY fun _ : ZMod q => Equiv.subLeft (1 - (q : ZMod Q))
  obtain ⟨B', hBPrimeDef⟩ : ∃ B' : SampleDomain → ZMod Q, B' = fun o => 1 - (q : ZMod Q) - B o := ⟨_, rfl⟩
  have hBPrimeNondeg : Uniform2 B' := by rw [hBPrimeDef]; exact hBPrimeNondeg2
  have hBPrimeIndepY : Indep B' Y := by rw [hBPrimeDef]; exact hShearBIndep
  obtain ⟨hShiftNondeg, -⟩ := Indep.shearMatrix hBPrimeNondeg hBPrimeIndepY fun y : ZMod q => Equiv.addRight (((y.val : ℤ)) : ZMod Q)
  have hShiftBPrimeNondeg : Uniform2 (shift2 B' (lift2 Y)) := hShiftNondeg
  have hBPrimeYNondeg : Uniform2 (pair2 B' Y) := nondegenerate_pair_iff.2 ⟨hBPrimeNondeg, hY, hBPrimeIndepY⟩
  have hBYPrimeNondeg : Uniform2 (pair2 B Y') := nondegenerate_pair_iff.2 ⟨hB, hYPrimeNondeg, hYPrimeIndepB.symm⟩
  have hshift : shift2 B (lift2 Y') = fun o => -(shift2 B' (lift2 Y) o) := by
    rw [hYPrimeDef, hBPrimeDef]
    funext o
    simp only [shift2, lift2]
    rw [Reflection.val_neg_one_sub_cast]
    ring
  have hBPrimePartitionEq : partitionValue w.A.toEquivariantModel B' = partitionValue w.A.toEquivariantModel B := by
    refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · rw [hBPrimeDef]
      exact congrArg (fun b => 1 - (q : ZMod Q) - b) h
    · rw [hBPrimeDef] at h
      simpa only [sub_right_inj] using h
  set bCell := partitionValue w.A.toEquivariantModel B with hPartitionAux
  have c1 : dist (_J.Y (shift2 B (lift2 Y')) ⊞₂ bCell) (ζ.Y Y' ⊞₂ bCell) ≤ 1 / sc.T := ζ.cell Q hQ hLogQLeHalfT _J B Y' hBYPrimeNondeg
  have c2 := ζ.cell Q hQ hLogQLeHalfT _J B' Y hBPrimeYNondeg
  rw [hBPrimePartitionEq] at c2
  have hShiftEstimate := dist_neg_le hT hLogQBound4 _J hShiftBPrimeNondeg
  rw [← hshift] at hShiftEstimate
  have hShiftDistLe : dist (_J.Y (shift2 B (lift2 Y')) ⊞₂ bCell) (_J.Y (shift2 B' (lift2 Y)) ⊞₂ bCell) ≤ 100 * sc.e := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    exact hShiftEstimate
  have key : dist (ζ.Y Y' ⊞₂ bCell) (ζ.Y Y ⊞₂ bCell) ≤ 2 / sc.T + 100 * sc.e := by
    have t := dist_triangle4 (ζ.Y Y' ⊞₂ bCell) (_J.Y (shift2 B (lift2 Y')) ⊞₂ bCell) (_J.Y (shift2 B' (lift2 Y)) ⊞₂ bCell)
      (ζ.Y Y ⊞₂ bCell)
    rw [dist_comm] at c1
    have h2 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [h2]
    linarith
  have hYPrimeDetermined : determinedBy Y' Y := by
    intro ω ω' h
    rw [hYPrimeDef]
    exact congrArg (fun y => -1 - y) h
  have fx : Invariant2 Y (ζ.Y Y') := ThreeTermComparison2.fixed_by_stabilizer_of_determined_by hYPrimeDetermined (ζ.fix Y' hYPrimeNondeg)
  have fx' : Invariant2 Y (ζ.Y Y) := ζ.fix Y hY
  have hc := dist_boxAdd_right_cancel (w := w) hBIndepY.symm (ζ.mean Y' hYPrimeNondeg) (ζ.mean Y hY) fx fx' (partitionElement_fixedByStabilizer hB.1)
  rw [hc, hYPrimeDef] at key
  exact key

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
