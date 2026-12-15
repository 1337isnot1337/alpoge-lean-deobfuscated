/- Reading edition
Defines shifted heights, their divided residues modulo prime powers, rescaled residue maps
and certificate coefficients, proving unit properties and congruences that convert
near-residue data into integer approximations.
-/

module
public import P.AuxiliaryBounds.I.IdealCosetBranchCertificates
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.N.NondegenerateDigitsAndResiduePartitions
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2.BranchCertificate
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}
  (T : w.BranchCertificate ω Y ζ)

def shiftedElement (P : Nat.Primes) : 𝓞 L := T.H + (T.m₀ : 𝓞 L) * T.u P

def cappedThreshold (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) :=
  (((w.primePowerReduction P (n + 1) (T.shiftedElement P)).val / (P : ℕ) : ℕ) : ZMod ((P : ℕ) ^ (n + 1)))

def reducedH (P : Nat.Primes) (n : ℕ) : ZMod ((P : ℕ) ^ (n + 1)) := w.primePowerReduction P (n + 1) T.H

def normalizedBranchResidue (P : Nat.Primes) (n : ℕ) (l : Bool × 𝓞 L) : ℤ :=
  (((T.cappedThreshold P n)⁻¹ * w.primePowerReduction P (n + 1) (T.branchSpace l)).val : ℤ)

def normalizedReducedDifference (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) :
    SampleDomain → ZMod ((P : ℕ) ^ (n + 1)) := fun o =>
  T.cappedThreshold P n * (T.reducedH P n)⁻¹ * w.primePowerReduction P (n + 1) (T.U' β N' o - T.U β N' o)

def rescale6 (P : Nat.Primes) (n : ℕ) (E : SampleDomain → ZMod ((P : ℕ) ^ n)) : SampleDomain → ZMod ((P : ℕ) ^ n) := fun o =>
  ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.cappedThreshold P n * (T.reducedH P n)⁻¹) * E o

def coordPair (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (P : Nat.Primes) (n : ℕ) : Fin 2 → SampleDomain → ℤ :=
  ![fun o => ((w.primePowerReduction P (n + 1) (T.U β N' o)).val : ℤ), fun o => ((T.normalizedReducedDifference β N' P n o).val : ℤ)]

variable {P : Nat.Primes} {n : ℕ}

theorem digitPair_dependsOn (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y) (hN : 2 ≤ N') (i : Fin 2) :
    DependsOn (T.coordPair β N' P n i) (w.branchIndexSet Y N' : Set CoordSlot) := by
  have hM : determinedBy (T.coordPair β N' P n i) (restrictTo (w.branchIndexSet Y N')) := by
    intro a b hab
    have h0 : a (digitIndex Y 0) = b (digitIndex Y 0) := congrFun hab ⟨digitIndex Y 0, by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices]⟩
    have h1 : a (digitIndex (w.cosetFiberSize Y N') 1) = b (digitIndex (w.cosetFiberSize Y N') 1) :=
      congrFun hab ⟨digitIndex (w.cosetFiberSize Y N') 1, by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices]⟩
    have h2 : a (digitIndex (w.cosetFiberSize Y N') 2) = b (digitIndex (w.cosetFiberSize Y N') 2) :=
      congrFun hab ⟨digitIndex (w.cosetFiberSize Y N') 2, by simp [Setup2.branchIndexSet, ZeroEstimates.sourceDigitIndices]⟩
    have hU : T.firstBranchVector β N' a = T.firstBranchVector β N' b := by simp only [firstBranchVector, coord2, h0, h1]
    have hU' : T.secondBranchVector β N' a = T.secondBranchVector β N' b := by simp only [secondBranchVector, coord2, h0, h2]
    have hUEq : T.U β N' a = T.U β N' b := by simp only [U, galoisIntegerLift, hU]
    have hUPrimeEq : T.U' β N' a = T.U' β N' b := by simp only [U', galoisIntegerLift, hU']
    fin_cases i
    · simp [coordPair, hUEq]
    · simp [coordPair, normalizedReducedDifference, hUEq, hUPrimeEq]
  exact Locality.dependsOn_of_determined (Locality.restrict_dependsOn _) hM

theorem cast_certificateBoxes (l : Bool × 𝓞 L) :
    ((T.normalizedBranchResidue P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) = (T.cappedThreshold P n)⁻¹ * w.primePowerReduction P (n + 1) (T.branchSpace l) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  simp only [normalizedBranchResidue, Int.cast_natCast, ZMod.natCast_zmod_val]

theorem height_mul_diff (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (o : SampleDomain) :
    T.H * T.scaledDifferenceQuotient β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hmem : T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
    ((T.exists_equiv_sub_mem_ideal_iff β N').choose_spec (coord2 Y 0 o) (coord2 Y 0 o) (coord2 (w.cosetFiberSize Y N') 2 o)
      (coord2 (w.cosetFiberSize Y N') 1 o)).2 rfl
  have hd := T.dvd _ hmem
  simp only [scaledDifferenceQuotient, dif_pos hd]
  exact hd.choose_spec.symm

theorem height_mul_branch_diff (β : L ≃ₐ[ℚ] L) (N' : ℕ) [NeZero Y] [NeZero N'] (l : Bool × 𝓞 L) (o : SampleDomain) :
    T.H * (T.affineBranchValue β N' l o - T.U β N' o) = T.branchSpace l * (T.U' β N' o - T.U β N' o) := by
  have hY := T.height_mul_diff β N' o
  rcases l with ⟨b, u⟩
  cases b
  · show T.H * (T.U β N' o + u * T.scaledDifferenceQuotient β N' o - T.U β N' o) = (T.m₀ : 𝓞 L) * u * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY
  · show T.H * (T.U' β N' o + u * T.scaledDifferenceQuotient β N' o - T.U β N' o) =
      (T.H + (T.m₀ : 𝓞 L) * u) * (T.U' β N' o - T.U β N' o)
    linear_combination u * hY

theorem ackermannBound_isUnit_and_spec (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) :
    IsUnit (T.cappedThreshold P n) ∧ w.primePowerReduction P (n + 1) (T.shiftedElement P) = ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * T.cappedThreshold P n := by
  have hS : P ∈ w.SubFamily := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.castHom_gatherAt hS (show 1 ≤ n + 1 by omega) (T.shiftedElement P)
  have h2 := w.castHom_gatherAt hS (show 2 ≤ n + 1 by omega) (T.shiftedElement P)
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1 h2
  have e1 : w.primePowerReduction P 1 (T.shiftedElement P) = 0 := T.primePowerReduction_one P hP
  have e2 : w.primePowerReduction P 2 (T.shiftedElement P) ≠ 0 := T.hResidueNeZero2 P hP
  rw [← h1, ZMod.natCast_eq_zero_iff, pow_one] at e1
  rw [← h2, Ne, ZMod.natCast_eq_zero_iff] at e2
  obtain ⟨k, hk⟩ := e1
  have hValDivPEqK : (w.primePowerReduction P (n + 1) (T.shiftedElement P)).val / (P : ℕ) = k := by
    rw [hk]; exact Nat.mul_div_cancel_left k hp.pos
  have hResidueEqK : T.cappedThreshold P n = (k : ZMod ((P : ℕ) ^ (n + 1))) := by
    unfold cappedThreshold; rw [hValDivPEqK]
  refine ⟨?_, ?_⟩
  · rw [hResidueEqK, ZMod.isUnit_iff_coprime]
    refine Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 ?_))
    rintro ⟨j, rfl⟩
    apply e2
    rw [hk]
    exact ⟨j, by ring⟩
  · rw [hResidueEqK, ← ZMod.natCast_zmod_val (w.primePowerReduction P (n + 1) (T.shiftedElement P)), hk, Nat.cast_mul]

theorem logHeight_isUnit (hIn : w.Support2 ω) (hP : P ∈ ω.S) : IsUnit (T.reducedH P n) := by
  have hS : P ∈ w.SubFamily := hIn hP
  have hp := P.2
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have h1 := w.castHom_gatherAt hS (show 1 ≤ n + 1 by omega) T.H
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  have hu := T.unit P hP
  rw [← h1, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hu
  unfold reducedH
  rw [← ZMod.natCast_zmod_val (w.primePowerReduction P (n + 1) T.H), ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right _ (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hu))

theorem gather_branch_eq (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n)
    (l : Bool × 𝓞 L) (o : SampleDomain) :
    w.primePowerReduction P (n + 1) (T.affineBranchValue β N' l o) =
      w.primePowerReduction P (n + 1) (T.U β N' o) + ((T.normalizedBranchResidue P n l : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) * T.normalizedReducedDifference β N' P n o := by
  have hS : P ∈ w.SubFamily := hIn hP
  have e1 := ZMod.inv_mul_of_unit _ (T.ackermannBound_isUnit_and_spec hIn hP hn).1
  have e2 := ZMod.inv_mul_of_unit _ (T.logHeight_isUnit (n := n) hIn hP)
  have hL := congrArg (w.reduction_exists P hS (n + 1)) (T.height_mul_branch_diff β N' l o)
  simp only [map_mul, map_sub] at hL
  rw [T.cast_certificateBoxes]
  simp only [normalizedReducedDifference, reducedH, w.prime_power_reduction_eq_of_mem hS, map_sub] at e2 ⊢
  linear_combination
    (-(w.reduction_exists P hS (n + 1) (T.affineBranchValue β N' l o) - w.reduction_exists P hS (n + 1) (T.U β N' o)) *
        (w.reduction_exists P hS (n + 1) T.H)⁻¹ * w.reduction_exists P hS (n + 1) T.H) * e1 +
      (-(w.reduction_exists P hS (n + 1) (T.affineBranchValue β N' l o) - w.reduction_exists P hS (n + 1) (T.U β N' o))) * e2 +
      ((T.cappedThreshold P n)⁻¹ * T.cappedThreshold P n * (w.reduction_exists P hS (n + 1) T.H)⁻¹) * hL

theorem branchSpace_true_shift (u : 𝓞 L) : T.branchSpace (true, u + T.u P) = T.branchSpace (false, u) + T.shiftedElement P := by
  show T.H + (T.m₀ : 𝓞 L) * (u + T.u P) = (T.m₀ : 𝓞 L) * u + (T.H + (T.m₀ : 𝓞 L) * T.u P)
  ring

theorem certificateBoxes_true_shift (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (u : 𝓞 L) :
    ((T.normalizedBranchResidue P n (true, u + T.u P) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) =
      ((T.normalizedBranchResidue P n (false, u) : ℤ) : ZMod ((P : ℕ) ^ (n + 1))) + ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) := by
  have e1 := ZMod.inv_mul_of_unit _ (T.ackermannBound_isUnit_and_spec hIn hP hn).1
  rw [T.cast_certificateBoxes, T.cast_certificateBoxes, T.branchSpace_true_shift, map_add, (T.ackermannBound_isUnit_and_spec hIn hP hn).2]
  linear_combination ((P : ℕ) : ZMod ((P : ℕ) ^ (n + 1))) * e1

theorem iota_eq_castHom_gather (hS : P ∈ w.SubFamily) (a : 𝓞 L) :
    w.ι P hS a = ZMod.castHom (dvd_pow_self (P : ℕ) (Nat.succ_ne_zero n)) (algClosureZMod P) (w.primePowerReduction P (n + 1) a) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have h1 := w.castHom_gatherAt hS (show 1 ≤ n + 1 by omega) a
  rw [ZMod.castHom_apply, ZMod.cast_eq_val] at h1
  rw [w.mapApply P hS a, ← w.prime_power_reduction_eq_of_mem hS, ← h1, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast, pow_one,
    ← CharP.cast_eq_mod (algClosureZMod P) (P : ℕ)]

theorem iota_branchSpace_eq (hIn : w.Support2 ω) (hP : P ∈ ω.S) (hn : 1 ≤ n) (l : Bool × 𝓞 L) :
    w.ι P (hIn hP) (T.branchSpace l) = (((T.cappedThreshold P n).val : ℕ) : algClosureZMod P) * ((T.normalizedBranchResidue P n l : ℤ) : algClosureZMod P) := by
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have e1 := ZMod.mul_inv_of_unit _ (T.ackermannBound_isUnit_and_spec hIn hP hn).1
  have hsplit : w.primePowerReduction P (n + 1) (T.branchSpace l) =
      T.cappedThreshold P n * ((T.cappedThreshold P n)⁻¹ * w.primePowerReduction P (n + 1) (T.branchSpace l)) := by
    linear_combination (-(w.primePowerReduction P (n + 1) (T.branchSpace l))) * e1
  rw [iota_eq_castHom_gather (n := n) (hIn hP), hsplit, map_mul, ZMod.castHom_apply, ZMod.castHom_apply,
    ZMod.cast_eq_val, ZMod.cast_eq_val, normalizedBranchResidue, Int.cast_natCast]

theorem bounds_digitPair (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] [NeZero ((P : ℕ) ^ n)] (hIn : w.Support2 ω)
    (hP : P ∈ ω.S) (hn : 1 ≤ n) {τ : ℝ} {E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hE : w.Bounds5 P n τ E (T.V β N')) :
    ZeroEstimates.Bounds5 τ ![E 0, T.rescale6 P n (E 1)] (T.coordPair β N' P n) := by
  have hS : P ∈ w.SubFamily := hIn hP
  haveI : NeZero ((P : ℕ) ^ (n + 1)) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hk := (T.ackermannBound_isUnit_and_spec hIn hP hn).1
  have hh := T.logHeight_isUnit (n := n) hIn hP
  have hcu : IsUnit (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))
      (T.cappedThreshold P n * (T.reducedH P n)⁻¹)) :=
    (hk.mul ⟨⟨(T.reducedH P n)⁻¹, T.reducedH P n, ZMod.inv_mul_of_unit _ hh, ZMod.mul_inv_of_unit _ hh⟩, rfl⟩).map
      (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)))
  have hcomp : ∀ a : 𝓞 L, (((w.primePowerReduction P (n + 1) a).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.primePowerReduction P n a := by
    intro a
    rw [Int.cast_natCast, w.prime_power_reduction_eq_of_mem hS, w.prime_power_reduction_eq_of_mem hS, w.atBadPrimes P hS n a]
  have hy : ∀ o, (((T.normalizedReducedDifference β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n)) =
      ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.cappedThreshold P n * (T.reducedH P n)⁻¹) *
        w.primePowerReduction P n (T.U' β N' o - T.U β N' o) := by
    intro o
    rw [Int.cast_natCast, ← ZMod.cast_eq_val, ← ZMod.castHom_apply (h := pow_dvd_pow (P : ℕ) (Nat.le_succ n))]
    simp only [normalizedReducedDifference, map_mul]
    rw [w.castHom_gatherAt hS (Nat.le_succ n)]
  refine ⟨Uniform2.of_same_fibres hE.1 fun o o' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp only [funext_iff, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, rescale6]
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨h0, by rw [h1]⟩
    · rintro ⟨h0, h1⟩
      exact ⟨h0, hcu.mul_left_cancel h1⟩
  · refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono ?_) (hE.2 0)
    intro o ho h0
    apply ho
    show E 0 o = (((w.primePowerReduction P (n + 1) (T.U β N' o)).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hcomp, h0]
    rfl
  · refine le_trans (AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_mono ?_) (hE.2 1)
    intro o ho h1
    apply ho
    show ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n)) (T.cappedThreshold P n * (T.reducedH P n)⁻¹) *
        E 1 o = (((T.normalizedReducedDifference β N' P n o).val : ℤ) : ZMod ((P : ℕ) ^ n))
    rw [hy, h1]
    rfl

end Setup2.BranchCertificate

end ZeroEstimates.Field.Quantitative2
