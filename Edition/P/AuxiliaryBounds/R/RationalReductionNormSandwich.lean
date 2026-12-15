/- Reading edition
Shows distinct projective points give nonzero cross determinants, deduces pairwise
nondivisibility at roots, and sandwiches reduced support norms between generic fiber norms
for most good primes using a height budget.
-/

module

public import P.AuxiliaryBounds.S.ShiftInvarianceAndProfileGaps
public import P.AuxiliaryBounds.R.ReducedFiltrationInterpolationBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable {A : ArithmeticModel} {d : DegreeTheory A}


private theorem point_to_model_ne_zero2 {K : Type} [Field K] (s : OnePoint K) : LocalModels.point2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [LocalModels.point2]
  | coe a => simp [LocalModels.point2]

theorem cross_det_ne_zero_of_ne {K : Type} [Field K] {s t : OnePoint K} (h : s ≠ t) :
    (LocalModels.point2 s).1 * (LocalModels.point2 t).2 - (LocalModels.point2 s).2 * (LocalModels.point2 t).1 ≠ 0 := by
  induction s using OnePoint.rec with
  | infty =>
    induction t using OnePoint.rec with
    | infty => exact absurd rfl h
    | coe b => simp [LocalModels.point2]
  | coe a =>
    induction t using OnePoint.rec with
    | infty => simp [LocalModels.point2]
    | coe b =>
      have hab : a ≠ b := fun e => h (by rw [e])
      simpa [LocalModels.point2, sub_eq_zero] using hab

theorem pairwise_not_dvd_det {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) (P : Nat.Primes) (nd : Fin k → OnePoint (algClosureZMod P))
    (hnd : Function.Injective nd) (hRowEq2 : ∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) :
    Pairwise fun v w => ¬ ((P : ℕ) : ℤ) ∣ E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0 := by
  intro v w hvw hdvd
  have hc : ((E.mappedLift v 0 0 * E.mappedLift w 0 1 - E.mappedLift v 0 1 * E.mappedLift w 0 0 : ℤ) : algClosureZMod P) = 0 :=
    (CharP.intCast_eq_zero_iff (algClosureZMod P) (P : ℕ) _).mpr hdvd
  push_cast at hc
  have hDetOne : ((E.mappedLift v).det : algClosureZMod P) = 1 := by rw [E.one v]; simp
  rw [Matrix.det_fin_two] at hDetOne
  push_cast at hDetOne
  have hx := hRowEq2 v
  have hy := hRowEq2 w
  simp only [evalFirstRow] at hx hy
  set a0 : algClosureZMod P := (E.mappedLift v 0 0 : algClosureZMod P)
  set a1 : algClosureZMod P := (E.mappedLift v 0 1 : algClosureZMod P)
  set entry00 : algClosureZMod P := (E.mappedLift w 0 0 : algClosureZMod P)
  set entry01 : algClosureZMod P := (E.mappedLift w 0 1 : algClosureZMod P)
  set x := LocalModels.point2 (nd v)
  set y := LocalModels.point2 (nd w)
  have hb : entry00 ≠ 0 ∨ entry01 ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have hDetOneW : ((E.mappedLift w).det : algClosureZMod P) = 1 := by rw [E.one w]; simp
    rw [Matrix.det_fin_two] at hDetOneW
    push_cast at hDetOneW
    have : (E.mappedLift w 0 0 : algClosureZMod P) = 0 := hcon.1
    have : (E.mappedLift w 0 1 : algClosureZMod P) = 0 := hcon.2
    simp_all
  have hay : a0 * y.1 + a1 * y.2 = 0 := by
    rcases hb with hb | hb
    · have : entry00 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a0 * hy - y.2 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
    · have : entry01 * (a0 * y.1 + a1 * y.2) = 0 := by linear_combination a1 * hy + y.1 * hc
      exact (mul_eq_zero.mp this).resolve_left hb
  have hD := cross_det_ne_zero_of_ne (hnd.ne hvw)
  have h0 : a0 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination y.2 * hx - x.2 * hay
  have h1 : a1 * (x.1 * y.2 - x.2 * y.1) = 0 := by linear_combination x.1 * hay - y.1 * hx
  have ha0 : a0 = 0 := (mul_eq_zero.mp h0).resolve_right hD
  have hA1Zero : a1 = 0 := (mul_eq_zero.mp h1).resolve_right hD
  rw [ha0, hA1Zero] at hDetOne
  simp at hDetOne

def reductionHeightBudget {k : ℕ} (d : DegreeTheory A) (E : ArithmeticModel.IntegralSupportData A k) : ℝ :=
  2 * E.degree2 * (∑ v, d.D (E.z v) + 2000 * E.degree2 ^ 2 * Real.log (2 * E.H * E.degree2))

open Classical in
theorem reduction_norm_sandwich (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {k : ℕ} (E : ArithmeticModel.IntegralSupportData A k) :
    (∀ (P : Nat.Primes) (nd : Fin k → OnePoint (algClosureZMod P)), Function.Injective nd →
      (∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.restrictValue P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        norm2 ((E.h A.mass).eval2 p) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2) ∧
    ω.ForMostGoodPrimes (2 * reductionHeightBudget d E / ω.Λ) fun P => ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.restrictValue P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm2 ((E.h A.mass).eval2 p) ^ 2 + 1 := by
  obtain ⟨reductionDefect, hDefect, hsum, hGood⟩ := hA.goodReduction E
  have key : ∀ (P : Nat.Primes) (nd : Fin k → OnePoint (algClosureZMod P)), Function.Injective nd →
      (∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.restrictValue P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 = norm2 ((E.h A.mass).eval2 p) ^ 2 + 2 * reductionDefect P := by
    intro P nd hnd hRowEq2 z hz s p hp
    obtain ⟨E', hEPrime⟩ := E.exists_reduction_of_distinct_rows_mod P (pairwise_not_dvd_det E P nd hnd hRowEq2)
    have h1 : supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s = E'.supportFiltration.eval2 (LocalModels.point2 s) := by
      refine supportFiberLimit_eq_filtration (P : ℕ) (Finset.univ.image nd) z s E' nd ?_ ?_ ?_
      · intro v; simp
      · intro v
        have := hRowEq2 v
        simp only [evalFirstRow] at this
        simp only [LocalModels.Data2.ratio_scalar_descends, hEPrime.1 v, intMatrixCast, Matrix.map_apply]
        exact this
      · intro v; rw [hEPrime.2.1 v, hz v]
    rw [h1]
    exact (hGood P E' hEPrime).1 p (LocalModels.point2 s) hp (point_to_model_ne_zero2 s)
  refine ⟨fun P nd hnd hRowEq2 z hz s p hp => ?_, ?_⟩
  · rw [key P nd hnd hRowEq2 z hz s p hp]
    linarith [hDefect P]
  · unfold PrimeWeights2.ForMostGoodPrimes
    set F := ω.S.filter fun P => ¬ ∀ nd : Fin k → OnePoint (algClosureZMod P), Function.Injective nd →
      (∀ v, evalFirstRow (E.mappedLift v) (LocalModels.point2 (nd v)) = 0) → ∀ (z : OnePoint (algClosureZMod P) → (A.res P).M.F),
      (∀ v, z (nd v) = A.restrictValue P (E.z v)) → ∀ (s : OnePoint (algClosureZMod P)) (p : ℚ × ℚ), p ≠ 0 →
        norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm2 ((E.h A.mass).eval2 p) ^ 2 + 1 with hF
    have hDefectGt : ∀ P ∈ F, 1 < 2 * reductionDefect P := by
      intro P hP
      rw [hF, Finset.mem_filter] at hP
      by_contra hle
      push_neg at hle
      apply hP.2
      intro nd hnd hRowEq2 z hz s p hp
      rw [key P nd hnd hRowEq2 z hz s p hp]
      linarith
    have hΛ := ω.lambda_pos2
    calc ∑ P ∈ F, ω.w P ≤ ∑ P ∈ F, 2 * reductionDefect P * Real.log P / ω.Λ := by
          apply Finset.sum_le_sum
          intro P hP
          have hS : P ∈ ω.S := (Finset.mem_filter.mp (hF ▸ hP)).1
          have hl : 0 ≤ Real.log P := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
          calc ω.w P ≤ Real.log P / ω.Λ := ω.hWeightLeLogDiv P hS
            _ ≤ 2 * reductionDefect P * Real.log P / ω.Λ := by
              apply div_le_div_of_nonneg_right _ hΛ.le
              nlinarith [hDefectGt P hP]
      _ = 2 * (∑ P ∈ F, reductionDefect P * Real.log P) / ω.Λ := by
          rw [Finset.mul_sum, Finset.sum_div]
          apply Finset.sum_congr rfl; intro P _; ring
      _ ≤ 2 * reductionHeightBudget d E / ω.Λ := by
          apply div_le_div_of_nonneg_right _ hΛ.le
          have := hsum F
          unfold reductionHeightBudget
          linarith


end ZeroEstimates
