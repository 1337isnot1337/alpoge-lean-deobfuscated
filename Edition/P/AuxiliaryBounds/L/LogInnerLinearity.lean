/- Reading edition
Proves the logarithmic inner product of profiles is symmetric, scales linearly in its
second argument and vanishes against zero. It extends this to finite weighted sums of
admissible profiles.
-/

module
public import P.AuxiliaryBounds.P.ProjectiveFiltrationWeightProfiles

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.PiecewiseExcess
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime]

theorem logInner_comm (γ γ' : ℝ → ℝ≥0) : weightInner p γ γ' = weightInner p γ' γ := by
  unfold weightInner
  congr 1
  funext μ
  ring

theorem logInner_smul_right (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : weightInner p δ (t • γ) = t * weightInner p δ γ := by
  unfold weightInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem log_inner_zero_right2 (δ : ℝ → ℝ≥0) : weightInner p δ 0 = 0 := by
  unfold weightInner
  simp

theorem admissible_sum {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, isAdmissibleWeight p (f q)) :
    isAdmissibleWeight p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact isAdmissibleWeight.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem logInner_weighted_sum {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, isAdmissibleWeight p (f q))
    {δ : ℝ → ℝ≥0} (hδ : isAdmissibleWeight p δ) :
    weightInner p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * weightInner p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using log_inner_zero_right2 (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, isAdmissibleWeight p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [weightInner_add_right (hq'.smul (w q)) (admissible_sum t _ fun r hr => (ht r hr).smul (w r)) hδ, logInner_smul_right,
      ih ht]

end ZeroEstimates.Cone.PiecewiseExcess
