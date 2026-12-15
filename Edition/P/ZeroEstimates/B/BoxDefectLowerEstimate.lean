/- Reading edition
Establishes the box defect lower bound for C ≥ 96 using the fact that the absolute
logarithm of a prime equals its logarithm.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.G.GridBoundedFiltrations
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.ZeroEstimates.G.GaussianDiscretizationDegreeBound

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

variable {A : ArithmeticModel} (d : DegreeTheory A)

theorem boxDefectLowerBound_of_le {C : ℝ} (hC : 96 ≤ C) : d.BoxDefectLowerBound C := by
  intro y z δ R hδ hR hYCondition hZCondition hy hz
  have hw : ∀ ℓ : Nat.Primes, |Real.log ℓ| ≤ 1 * Real.log ℓ := fun ℓ => by
    rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]
  have hχ : ∀ S S' : A.M.Sub Unit, A.Generated S → A.Generated S' →
      d.deg S + d.deg S' + ∑' ℓ : Nat.Primes, Real.log ℓ * A.localJoinDefect ℓ S S' - 4 ≤
        d.deg (S ⊔ S') + d.deg (S ⊓ S') := by
    intro S S' hS hS'
    have := d.sup_left hS hS'
    simpa using this
  have hm := d.integral_add_le_merge hδ hR hYCondition hZCondition hy hz (fun S => d.deg S) (deg_bot_unit d) (deg_top_unit d)
    (fun ℓ => Real.log ℓ) 1 hw 4 (by norm_num) hχ
  have hl : 0 ≤ R * Real.log (2 * R / δ) :=
    mul_nonneg (by linarith) (Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith))
  have key : 96 * (R * Real.log (2 * R / δ)) ≤ C * (R * Real.log (2 * R / δ)) :=
    mul_le_mul_of_nonneg_right hC hl
  unfold DegreeTheory.boxDegreeDefect DegreeTheory.D
  nlinarith

end ZeroEstimates.BoxEstimates
