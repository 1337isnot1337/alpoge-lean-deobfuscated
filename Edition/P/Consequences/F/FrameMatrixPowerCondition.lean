/- Reading edition
Uses a uniform torsion degree bound and the curve hypotheses to establish a matrix
condition that fails initially but holds at some exponent 6m with 1 ≤ m ≤ d.
-/

module
public import P.Consequences.N.NonCMExcludesExceptionalJInvariants
public import P.Consequences.C.CompatibleGeneratorsIntertwineFrameJ
public import P.Consequences.S.ScalarPowerOfInertiaComparison
public import P.Consequences.E.ExceptionalPrimesForScalarInertia
public import P.Consequences.V.VanishingOrderOfNaturalProducts

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem frame_matrix_power_condition : isogenyMatrixPowerScalar := by
  intro B hB F _ _ W p d _ L _ _ f a b hReductionBound hd hp hPCondition hab hUpdate
  obtain ⟨hΔ, hExpFactor, hReductionCondition, -⟩ := hReductionBound
  have hj := j_inv_ne_zero_of_no_cm hΔ hExpFactor
  have hj' := j_inv_ne_1728_of_no_cm hΔ hExpFactor
  obtain ⟨X₀, hXZero, hgen⟩ :=
    exists_primitive_compatible (fun _ hα => frame_lattice_multiplier_is_integer f hΔ hExpFactor a hα) hUpdate
  have hGeneratorBound := affine_generator_det_le_degree_bound hB f hΔ hExpFactor hd a b hXZero hgen
  have hpos : 0 < X₀.det := hXZero.1
  have hn : 1000 * X₀.det < p := by
    have : ((1000 * B (60 * d ^ 2) : ℕ) : ℤ) < p := by exact_mod_cast hPCondition
    push_cast at this
    linarith
  have hDetMapCast : (X₀.map ((↑) : ℤ → ZMod p)).det = ((X₀.det : ℤ) : ZMod p) := by
    rw [show X₀.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix X₀ from rfl,
      ← RingHom.map_det]
    rfl
  have hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [hDetMapCast]
    intro h
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    have := Int.le_of_dvd hpos h
    linarith
  obtain ⟨M, hMLower, hMp, hM⟩ :=
    exists_exceptional_factor_nonscalar f hReductionCondition hp a b hab hXZero hn
  refine ⟨X₀, X₀.map ((↑) : ℤ → ZMod p), M, rfl, hgen, hY,
    generator_intertwines_frame_j hB f hΔ hj hj' hExpFactor hd hp hPCondition a b hXZero hgen hY, hMLower, hMp, ?_⟩
  intro w s hw hPlaceCondition hs hsab
  refine ⟨hM w s hw hPlaceCondition hs hsab, ?_⟩
  have hSixPOrderZero : projectiveVanishingOrder w (6 * p : L) = 0 := by
    have h := order_left_eq_zero_of_mul (w := w) (x := 6 * p) (y := M) hMLower.ne'
      (by push_cast; exact hw)
    push_cast at h
    exact h
  exact exists_scalar_inertia_comparison_pow hB f hΔ hj hj' hExpFactor hd hp hPCondition a b hXZero hgen w s hSixPOrderZero hPlaceCondition hs hsab

end ArithmeticResults.DegreeTheory
