/- Reading edition
Proves that every stage quantity of the plurisubharmonic barrier construction depends
measurably on the parameter μ whenever its inputs A, P and the weights W are measurable.
The quantities include the profiles, excesses, bounds and Ackermann-type bound.
-/

module
public import P.ZeroEstimates.A.AdjustedProfileInterlacingAndGap
public import P.AuxiliaryBounds.I.IntegerShearBranchingData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.BarrierStageProfiles
open ZeroEstimates.ExceptionRate

variable {e : ℝ} {n : ℕ}

section Auxiliary35

variable {A P : ℝ → ℝ} {W : ℝ → ℕ → ℝ}

theorem measurable_T (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.T e (A μ) (P μ) (W μ) i := by
  induction i with
  | zero =>
    simp only [ExceptionRate.T, ExceptionRate.thresholdCap]
    exact (measurable_const.min ((measurable_const.sub hA).add hP)).min
      (((hW 0).add_const _).sub_const _)
  | succ i ih =>
    simp only [ExceptionRate.T]
    exact measurable_const.max ((ih.min (((hW _).add_const _).sub_const _)).min
      (((ih.add (hW i)).add (hW _)).sub_const _))

theorem measurable_barrier (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.cappedThreshold e (A μ) (P μ) (W μ) i := by
  have hT : Measurable fun μ => ExceptionRate.T e (A μ) (P μ) (W μ) i := measurable_T hA hP hW i
  unfold ExceptionRate.cappedThreshold
  exact Measurable.ite (measurableSet_lt (hA.sub hP) hT) hT (hT.min hP)

theorem measurable_q (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.q e (A μ) (P μ) (W μ) n i := by
  unfold ExceptionRate.q
  exact (measurable_barrier hA hP hW i).add
    (Finset.measurable_sum _ fun l _ => (measurable_T hA hP hW l).add (measurable_barrier hA hP hW l))

theorem measurable_p (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.p e (A μ) (P μ) (W μ) n i := by
  unfold ExceptionRate.p ExceptionRate.tau2
  exact (measurable_q hA hP hW i).add ((measurable_T hA hP hW i).sub (measurable_barrier hA hP hW i))

theorem measurable_aPrime (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.a' e (A μ) (P μ) (W μ) n i := by
  unfold ExceptionRate.a'
  exact ((hW i).add_const 1).add (measurable_q hA hP hW i)

theorem measurable_cPrime (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.c' e (A μ) (P μ) (W μ) n i := by
  unfold ExceptionRate.c'
  exact (hW i).add (measurable_p hA hP hW i)

theorem measurable_slack (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.upperProfile2 e (A μ) (P μ) (W μ) n i := by
  cases i with
  | zero =>
    simp only [ExceptionRate.upperProfile2]
    exact measurable_aPrime hA hP hW 0
  | succ i =>
    simp only [ExceptionRate.upperProfile2, ExceptionRate.mean2]
    exact (measurable_aPrime hA hP hW _).min (((measurable_aPrime hA hP hW _).add (measurable_cPrime hA hP hW i)).div_const 2)

theorem measurable_gap (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.lowerProfile e (A μ) (P μ) (W μ) n i := by
  unfold ExceptionRate.lowerProfile ExceptionRate.mean2
  exact (measurable_cPrime hA hP hW i).max (((measurable_aPrime hA hP hW _).add (measurable_cPrime hA hP hW i)).div_const 2)

theorem measurable_weight (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.scaledThreshold e (A μ) (P μ) (W μ) i := by
  unfold ExceptionRate.scaledThreshold ThresholdIteration.upperThreshold2 ThresholdIteration.shiftedProfile2 ExceptionRate.indicatorWeight
  exact (((((Measurable.ite (MeasurableSet.const (i = 0))
    ((hW 0).add ((((hA.const_mul 2).sub_const 1).sub (hP.const_mul 2)).max measurable_const))
    (hW (i - 1))).add (hW i)).div_const 2).sub_const e).max measurable_const)

theorem measurable_ratio (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.upperExcess e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => ExceptionRate.scaledThreshold e (A μ) (P μ) (W μ) i := measurable_weight hA hP hW i
  unfold ExceptionRate.upperExcess
  exact ((measurable_p hA hP hW i).add hb).add (measurable_barrier hA hP hW i)

theorem measurable_drift (hA : Measurable A) (hP : Measurable P) (hW : ∀ i, Measurable fun μ => W μ i) (i : ℕ) :
    Measurable fun μ => ExceptionRate.lowerExcess e (A μ) (P μ) (W μ) n i := by
  have hb : Measurable fun μ => ExceptionRate.sideLength3 e (W μ) i := by
    unfold ExceptionRate.sideLength3 ThresholdIteration.lowerThreshold2
    exact ((((hW i).add (hW (i + 1))).div_const 2).sub_const e).max measurable_const
  unfold ExceptionRate.lowerExcess
  exact ((measurable_q hA hP hW i).add hb).sub (measurable_barrier hA hP hW i)

end Auxiliary35

end ZeroEstimates.BarrierStageProfiles
