/- Reading edition
Uses small ideal generators and residues in number fields to clear denominators of a
matrix conjugator, with explicit bounds polynomial in the discriminant and depending only
on the size N and degree r.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.M.MinkowskiSmallElementsInNumberFields
import P.Varieties.B.BoundedIndexLatticeBases
set_option autoImplicit false

namespace ProjectiveVarieties2
open NumberField SmoothHypersurfaces2

theorem conjugator_denominator_clearing : DirectionsIncluded → SmallIdealGeneratorsAndResidues → ConjugatorDenominatorClearing := by
  intro o hConst N r
  obtain ⟨c₀, h⟩ := hConst r
  refine ⟨c₀ ^ N + c₀ * N + c₀ + 2, fun K _ _ hr M D g hgMem hg => ?_⟩
  generalize hc : c₀ ^ N + c₀ * N + c₀ + 2 = c
  have d := MinkowskiSmallElements.one_le_abs_discr3 K
  have q := Nat.zero_le (c₀ ^ N)
  have q' := Nat.zero_le (c₀ * N)
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hgMem
  obtain ⟨h1, h2⟩ := h K hr (D ^ 2) (Nat.pow_pos hgMem)
  obtain ⟨γ, t, t0, t1, a, b⟩ := BoundedIndexLatticeBases.exists_bounded_lattice_basis_change o.heightInput g hgMem (IntegralSize (c₀ * (D ^ 2 : ℕ) * |(discr K : ℝ)| ^ c₀))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ?_, fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  · rw [mul_pow, ← pow_mul, ← Nat.cast_pow]
    exact MinkowskiSmallElements.up d (by omega) (by omega)
  · rw [mul_pow, ← mul_assoc, Nat.cast_pow]
    exact mul_le_mul (MinkowskiSmallElements.up D1 (by omega) (by omega)) (pow_le_pow_right₀ d (by omega)) (by positivity) (by positivity)

end ProjectiveVarieties2
