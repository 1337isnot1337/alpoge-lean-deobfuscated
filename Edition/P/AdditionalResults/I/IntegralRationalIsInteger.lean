/- Reading edition
Proves that a complex number which is integral over ℤ and equal to a rational number is in
fact an integer.
-/

module

public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot

@[expose] public section

open Complex

noncomputable section

namespace ModularInvariant

theorem exists_int_of_integral_rational {z : ℂ} (hz : IsIntegral ℤ z) (hq : ∃ r : ℚ, z = r) :
    ∃ n : ℤ, z = n := by
  obtain ⟨r, rfl⟩ := hq
  have hr : IsIntegral ℤ r := by
    have hf : Function.Injective ((Algebra.ofId ℚ ℂ).restrictScalars ℤ) :=
      (algebraMap ℚ ℂ).injective
    rw [← isIntegral_algHom_iff _ hf]
    simpa using hz
  obtain ⟨n, hn⟩ := (IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hr
  exact ⟨n, by rw [← hn]; simp⟩

end ModularInvariant
