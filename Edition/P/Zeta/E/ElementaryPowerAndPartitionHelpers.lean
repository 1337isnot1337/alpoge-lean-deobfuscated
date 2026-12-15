/- Reading edition
Proves elementary real-power and logarithm-exponential inequalities together with
fiber-invariance of the model partition element under maps sharing the same kernel
equivalence relation.
-/

module
public import P.Zeta.G.GradedFamilyConstructions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.BaseMiscLemmas

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem le_rpow_inv_of_pow_le2 {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem partitionElement_congr_kernel {w : ZeroEstimates.Setup2} {Γ Δ Δ' : Type} (X : SampleDomain → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    partitionValue w.A.toEquivariantModel (fun o => f (X o)) = partitionValue w.A.toEquivariantModel (fun o => f' (X o)) := by
  unfold partitionValue
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem exp_le_natCast_of_le_log {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end ZetaTheory.Base.BaseMiscLemmas
