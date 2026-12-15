/- Reading edition
Defines option-extended and field-averaged profiles and shows that averaging the line
matrix coefficients reproduces coefficient slots, so the averaged prime correlation over
affine lines equals the correlation of the averaged weighted sum.
-/

module

public import P.Zeta.A.AffineLineAveragingIdentity
public import P.Zeta.B.BalancedPartialMaps

@[expose] public section

namespace ZetaTheory.ParameterEstimates

open Real

variable {G : Type*} [Group G] [Fintype G]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

def optionProfile {K : Type} (g : K → ℕ → ℝ) : Option K → ℕ → ℝ
  | none => fun _ => 0
  | some t => g t

noncomputable def averagedProfile (fibreType : ℕ → Type) (g : ∀ n, fibreType n → ℕ → ℝ) (ρ : ∀ n, F → Option (fibreType n)) :
    G → ℕ → ℕ → ℕ → ℝ :=
  fun _ _ n j => (Fintype.card F : ℝ)⁻¹ * ∑ y, optionProfile (g n) (ρ n y) j

open scoped Classical in
noncomputable def indexedShiftedStepCoeff (η : ℝ) (fibreType : ℕ → Type) (g : ∀ n, fibreType n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (fibreType n)) (component2 : ι → G) (num start : ι → ℕ) (i : ι) (y : F) : G → ℝ → ℝ :=
  fun τ u => if component2 i = τ then shiftedStepFunction η (optionProfile (g (num i)) (ρ (num i) y)) (start i) u else 0

theorem mul_sum_firstVariableCoeff {Y : Type} [Fintype Y] (η : ℝ) (ψ : Y → ℕ → ℝ) (c : ℝ) (s : ℕ) (u : ℝ) :
    c * ∑ y, shiftedStepFunction η (ψ y) s u = shiftedStepFunction η (fun j => c * ∑ y, ψ y j) s u := by
  unfold shiftedStepFunction
  split_ifs <;> simp

theorem fiberAverage_lineMatrix_eq_coefficientSlot (η : ℝ) (fibreType : ℕ → Type) (g : ∀ n, fibreType n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (fibreType n)) (component2 : ι → G) (num start : ι → ℕ) (i : ι) :
    fiberAverage (indexedShiftedStepCoeff η fibreType g ρ component2 num start i) =
      shiftedStepCoeff η (averagedProfile (G := G) fibreType g ρ) component2 num start i := by
  classical
  funext τ u
  simp only [fiberAverage, indexedShiftedStepCoeff, shiftedStepCoeff, averagedProfile, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  split_ifs
  · exact mul_sum_firstVariableCoeff η _ _ _ _
  · simp

theorem sum_fiberAverage_lineMatrix_eq_weightedSum (η : ℝ) (fibreType : ℕ → Type) (g : ∀ n, fibreType n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (fibreType n)) (component2 : ι → G) (num start : ι → ℕ) :
    ∑ i, fiberAverage (indexedShiftedStepCoeff η fibreType g ρ component2 num start i) =
      stepSum η (averagedProfile (G := G) fibreType g ρ) component2 num start := by
  rw [weightedSum_eq_sum_coefficientSlots]
  exact Finset.sum_congr rfl fun i _ => fiberAverage_lineMatrix_eq_coefficientSlot η fibreType g ρ component2 num start i

theorem pairAverage_correlation_lineMatrix_eq (sh : G → ℕ → ℝ) (K0 : ℕ) (T : ℝ) {η β : ℝ} (hη : 0 < η)
    (hβ : β ≤ Real.log 2) (fibreType : ℕ → Type) (g : ∀ n, fibreType n → ℕ → ℝ)
    (ρ : ∀ n, F → Option (fibreType n)) (hg0 : ∀ n t (j : ℕ), β < ((j : ℝ) + 1) * η → g n t j = 0)
    (hgb : ∀ n t j, |g n t j| ≤ n) (component2 : ι → G) (num start : ι → ℕ) (e : ι → F)
    (he : Function.Injective e) :
    pairAverage (fun index => ZetaTheory.primeShiftCorrelation sh K0 T
        (affineLineSum e (indexedShiftedStepCoeff η fibreType g ρ component2 num start) index)) =
      ZetaTheory.primeShiftCorrelation sh K0 T (stepSum η (averagedProfile (G := G) fibreType g ρ) component2 num start) := by
  classical
  have hZeroAboveBeta : ∀ n (o : Option (fibreType n)) (j : ℕ), β < ((j : ℝ) + 1) * η → optionProfile (g n) o j = 0 := by
    intro n o j hj
    cases o with
    | none => rfl
    | some t => exact hg0 n t j hj
  have hCoeffAbs2 : ∀ n (o : Option (fibreType n)) (j : ℕ), |optionProfile (g n) o j| ≤ n := by
    intro n o j
    cases o with
    | none => simp [optionProfile]
    | some t => exact hgb n t j
  have hX : ∀ i y, ShiftChainCondition (indexedShiftedStepCoeff η fibreType g ρ component2 num start i y) := by
    intro i y τ
    refine ⟨?_, num i, fun u => ?_⟩
    · unfold indexedShiftedStepCoeff
      split_ifs
      · exact measurable_firstVariableCoeff _ _ _
      · exact measurable_const
    · unfold indexedShiftedStepCoeff
      split_ifs
      · exact abs_firstVariableCoeff_le (Nat.cast_nonneg _) (hCoeffAbs2 _ _) _ _
      · simp
  have hA : ∀ i, ∃ A : ℝ, ∀ y τ v, indexedShiftedStepCoeff η fibreType g ρ component2 num start i y τ v ≠ 0 →
      A ≤ v ∧ v < A + β := by
    intro i
    refine ⟨(start i : ℝ) * η, fun y τ v hStartCondition => ?_⟩
    unfold indexedShiftedStepCoeff at hStartCondition
    split_ifs at hStartCondition
    · exact firstVariableCoeff_support hη (hZeroAboveBeta _ _) hStartCondition
    · exact absurd rfl hStartCondition
  rw [← sum_fiberAverage_lineMatrix_eq_weightedSum]
  exact pairAverage_correlation_eq_of_short_support sh K0 T e he _ hX hβ hA

end ZetaTheory.ParameterEstimates
