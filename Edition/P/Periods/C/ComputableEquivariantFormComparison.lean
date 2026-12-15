/- Reading edition
Combines effective trace dual and polarization bounds with a computable dimension bound to
obtain a computable two-variable comparison bound for equivariant forms.
-/

import P.Periods.P.PeriodHeightAndTorsionValueBounds
import P.Periods.T.ThetaCertificateCorrespondences
import P.Periods.P.PolarizationComparisonForIsomorphicVarieties

namespace PeriodLatticeRealization

variable {β D S : ℕ → ℕ}

theorem comparisonBound_of_traceDual (h : ∀ n, HoldsForBoundedFields (β n) n fun F => HasTraceDuality F.complex (D n).factorial) :
    PolarizationComparisonBound β fun n k => polarizationComparisonConst (D n + k + 2 * β n) := by
  intro n k K _ A e g F hb hg hK good B F' χ E E' _ hE hEAux inv inv' iso
  have d : k.factorial ∣ (D n + k + 2 * β n).factorial := Nat.factorial_dvd_factorial (le_add_right le_add_self)
  exact iso.exists_polarization_comparison F F' (le_add_left (Nat.mul_le_mul_left 2 hg)) ((h n K A e g F hb hg hK good).of_dvd3
    (Nat.factorial_dvd_factorial (le_add_right le_self_add))) (hE.of_dvd3 d) (hEAux.of_dvd3 d) inv inv'

theorem exists_computable_equivariant_bound (hβ : Computable β) (b : EffectiveTraceDualAndPolarization β) : ∃ H, Computable₂ H ∧ PolarizationComparisonBound β H := by
  obtain ⟨D, hD, b⟩ := b
  exact ⟨fun n k => polarizationComparisonConst (D n + k + 2 * β n), computable_polarizationComparisonConst.comp (by fun_prop),
    comparisonBound_of_traceDual fun n K _ A e g F hb hg hK good => (b n K A e g F hb hg hK good).1⟩

namespace Witnesses

def adjustedEquivariantComparisonBound (b S k : ℕ) : ℕ := polarizationComparisonConst (sumOfFactorialBounds (S + 16 * b) + k + 2 * b)

theorem comparisonBound_of_effective (s : ∀ n, GeneratedByShort (β n) n (S n)) : PolarizationComparisonBound β fun n k => adjustedEquivariantComparisonBound (β n) (S n) k :=
  comparisonBound_of_traceDual (D := fun n => sumOfFactorialBounds (S n + 16 * β n)) fun n K _ A e g F hb hg hK good =>
    ((s n).trace_duality_and_polarization le_rfl K A e g F hb hg hK good).1

end Witnesses

end PeriodLatticeRealization
