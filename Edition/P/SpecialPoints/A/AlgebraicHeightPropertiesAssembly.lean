/- Reading edition
Shows bounded-height algebraic numbers are closed under inversion and ring maps, reflect
through injective maps, and combines root estimates to prove the full list of algebraic
height properties.
-/

import P.SpecialPoints.Q.QuantitativeAlgebraAndDefinabilityStatements
import P.SpecialPoints.R.RootsOfBoundedIntegerPolynomials

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.K.EqualityExpansion
open Polynomial

theorem bounded_inv {K : Type} [Field K] {R : ℕ} {z : K} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R z⁻¹ := let ⟨_, a, b, c, e⟩ := h; inv2 a c b e
theorem height_bound_map {K K' : Type} [CommRing K] [CommRing K'] (f : K →+* K') {R : ℕ} {z : K} (h : flagWeightsSatisfy R z) : flagWeightsSatisfy R (f z) :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (aeval_algHom_apply f.toIntAlgHom z P).trans ((congrArg f u.2.2.2).trans f.map_zero)⟩
theorem bound_of_injective_map {K K' : Type} [Field K] [Field K'] (f : K →+* K') {R : ℕ} {z : K} (h : flagWeightsSatisfy R (f z)) : flagWeightsSatisfy R z :=
  h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1, (map_eq_zero f).1 ((aeval_algHom_apply f.toIntAlgHom z P).symm.trans u.2.2.2)⟩
theorem algebraic_height_properties : algebraicHeightProperties := fun R z h => by
  have n : ∀ w : ℂ, flagWeightsSatisfy R w → ‖w‖ ≤ R + 1 := fun w ⟨_, a, _, c, e⟩ => norm2 a c e
  have d : ∀ q : ℚ, flagWeightsSatisfy R q → q.den ≤ R := fun q ⟨_, a, _, c, e⟩ => den a c e
  have i : IsIntegral ℤ (R.factorial * z) := let ⟨_, a, _, c, e⟩ := h; int a c e
  refine ⟨n z h, fun z0 => ?_, bounded_inv h, fun σ => height_bound_map σ.toRingHom h, i,
    fun p hp l V v => mem_hom_iff_intertwines v ((hp.coprime_iff_not_dvd.2 (mt hp.dvd_factorial.1 l.not_ge)).symm) i, ?_⟩
  · have := n _ (bounded_inv h)
    rwa [norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 z0)] at this
  rintro q rfl
  have k : flagWeightsSatisfy R q := bound_of_injective_map (Rat.castHom ℂ) h
  refine ⟨d q k, ?_⟩
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  have := d _ (bounded_inv k)
  rw [Rat.den_inv_of_ne_zero q0] at this
  rw [Int.abs_eq_natAbs]
  exact_mod_cast this

end PureShimuraBounds2.K.EqualityExpansion
