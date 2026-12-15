import Statements.ClassGroupsAndFields

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ClassTorsion

open NumberField
open ClassGroupsAndFields.ExplicitBounds.CountingFieldsBounds.TowerConstants (fiveExponentialsConstant)

/-- A number field has nonzero discriminant (Mathlib), and a
nonzero integer has absolute value at least `1`. -/
theorem one_le_abs_discr (K : Type) [Field K] [NumberField K] :
    (1 : ℝ) ≤ |(discr K : ℝ)| := by
  have hD : discr K ≠ 0 := NumberField.discr_ne_zero K
  have h : 1 ≤ |discr K| := Int.one_le_abs hD
  exact_mod_cast h

/-- Classical torsion estimate, uniform in the field once the degree `d` and the
exponent `l` are fixed. For every `ε > 0` there is a parameter `n` such that
`#Cl(K)[l] ≤ fiveExponentialsConstant ((d + 1) * l) n * |disc K| ^ ε`
holds for every number field `K` of degree `d`. -/
theorem torsion_le_disc_rpow (cl : ClassGroupsAndFields.Statement)
    (d l : ℕ) (hl : 0 < l) (ε : ℝ) (hε : 0 < ε) :
    ∃ n : ℕ, ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
      (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
        (fiveExponentialsConstant ((d + 1) * l) n : ℝ) * |(discr K : ℝ)| ^ ε := by
  obtain ⟨g, hg⟩ := exists_nat_one_div_lt hε
  refine ⟨g, ?_⟩
  intro K _ _ hK
  have hTor := cl.1.2.2.2.2
  have hT : (Nat.card {c : ClassGroup (𝓞 K) // c ^ l = 1} : ℝ) ≤
      (fiveExponentialsConstant ((d + 1) * l) g : ℝ) *
        |(discr K : ℝ)| ^ (1 / ((g : ℝ) + 1)) :=
    hTor d l g hl K hK
  -- Since `|disc K| ≥ 1`, increasing the exponent to `ε` only increases the power.
  have hpow : |(discr K : ℝ)| ^ (1 / ((g : ℝ) + 1)) ≤ |(discr K : ℝ)| ^ ε :=
    Real.rpow_le_rpow_of_exponent_le (one_le_abs_discr K) hg.le
  exact hT.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _))

end ClassTorsion
