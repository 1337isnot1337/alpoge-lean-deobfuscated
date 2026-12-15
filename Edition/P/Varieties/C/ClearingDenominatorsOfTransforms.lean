/- Reading edition
Shows that a matrix with bounded denominator can be corrected by another invertible matrix
and a bounded integer scaling so that the product is integral with controlled entry
heights.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.M.MinkowskiSmallElementsInNumberFields
import P.Varieties.B.BoundedIndexLatticeBases
set_option autoImplicit false

namespace ProjectiveVarieties2.E
open NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

theorem clear_denominators_of_transform : DirectionsIncluded → ArithmeticToolkit → SmallIdealGenerators → ConjugatorDenominatorClearing2 := by
  rintro o e ⟨c, h⟩
  refine ⟨fun σ => σ + (c + 3), ((e.addClosure id fun _ => c + 3).2 .id (.const _)).1, fun σ N hN K _ _ M D g hDegreeBound hg => ?_⟩
  have d := MinkowskiSmallElements.one_le_abs_discr3 K
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ D := by exact_mod_cast hDegreeBound
  obtain ⟨h1, h2⟩ := h K (D ^ 2) (Nat.pow_pos hDegreeBound)
  generalize |(discr K : ℝ)| = x at d h1 h2 ⊢
  generalize finrank ℚ K = r at r1 h1 h2 ⊢
  have p : 0 ≤ rowSchedule c r x := (zero_le_one.trans d).trans (e.heightBound19 c 0 r 0 0 x 0 r1 d).1
  have hOneLeMul := one_le_mul_of_one_le_of_one_le D1 d
  obtain ⟨γ, t, t0, t1, a, b⟩ := BoundedIndexLatticeBases.exists_bounded_lattice_basis_change o.heightInput g hDegreeBound (IntegralSize ((D ^ 2 : ℕ) * rowSchedule c r x))
    ⟨isIntegral_zero, fun ι => by rw [map_zero, norm_zero]; positivity⟩ h1 h2 hg
  refine ⟨γ, t, t0, t1.trans ((e.heightBound19 c 0 r 0 N x 0 r1 d).2.2.2.2.1.trans ((e.heightBound19 (c + N) (σ + (c + 3)) r r 0 x x r1 d).2.2.1 (by omega) le_rfl le_rfl)),
    fun O v i j => by simpa only [Nat.cast_one, one_mul] using a O v i j, fun i j => ⟨(b i j).1, fun ι => ((b i j).2 ι).trans ?_⟩⟩
  have k := e.heightBound19 0 0 r 0 2 (D * x) 0 r1 hOneLeMul
  have hDSqLe : (D : ℝ) ^ 2 ≤ rowSchedule (0 + 2) r (D * x) := (pow_le_pow_left₀ (by positivity) ((le_mul_of_one_le_right (by positivity) d).trans k.1) 2).trans k.2.2.2.2.1
  have hMonoBound := (e.heightBound19 c c r r 0 x (D * x) r1 d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (by linarith) D1)
  rw [Nat.cast_pow]
  exact (mul_le_mul hDSqLe hMonoBound p ((sq_nonneg _).trans hDSqLe)).trans ((e.heightBound19 (0 + 2) c r 0 0 (D * x) 0 r1 hOneLeMul).2.2.2.1.trans
    ((e.heightBound19 (0 + 2 + c + 1) (σ + (c + 3)) r r 0 (D * x) (D * x) r1 hOneLeMul).2.2.1 (by omega) le_rfl le_rfl))

end ProjectiveVarieties2.E
