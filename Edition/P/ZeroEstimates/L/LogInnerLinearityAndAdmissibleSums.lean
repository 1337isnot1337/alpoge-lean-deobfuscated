/- Reading edition
Establishes symmetry, right scaling, zero vanishing, and finite linear combination
expansion for the logarithmic inner product on admissible weights, together with closure
of admissible weights under finite sums.
-/

module
public import P.ZeroEstimates.P.ProjectiveFiltrationProfilesAndDiscrepancy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Cone.WindowConstruction2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels

variable {p : ℕ} [Fact p.Prime]

theorem logInner_comm (γ γ' : ℝ → ℝ≥0) : logInner p γ γ' = logInner p γ' γ := by
  unfold logInner
  congr 1
  funext μ
  ring

theorem logInner_smul_right (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : logInner p δ (t • γ) = t * logInner p δ γ := by
  unfold logInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem log_inner_zero_right2 (δ : ℝ → ℝ≥0) : logInner p δ 0 = 0 := by
  unfold logInner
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
    logInner p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * logInner p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using log_inner_zero_right2 (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, isAdmissibleWeight p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [logInner_add_right (hq'.smul (w q)) (admissible_sum t _ fun r hr => (ht r hr).smul (w r)) hδ, logInner_smul_right,
      ih ht]

end ZeroEstimates.Cone.WindowConstruction2
