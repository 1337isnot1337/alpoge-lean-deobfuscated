/- Reading edition
Combines p-adic estimates for point quotients with a quadratic approximation near the
identity to exclude nontrivial nearby prime-to-p torsion and prove eventual inertia
invariance.
-/

import P.AdditionalResults.P.PrimeToPTorsionInertiaStatement
import P.AdditionalResults.I.IntegralAffineCoordinatesForPoints

namespace AbelianVarietyArithmetic.TorsionInertia

open CategoryTheory AlgebraicGeometry MonObj Filter ArithmeticAuxiliaries Algebra.TensorProduct
open scoped TensorProduct
variable {M : ComplexSubfield} [NumberField M] {A : AbelianVariety3 M} (C : CoordinateChart A.X.hom) {C₀ : CoordinateChart A.X.hom} {ε : C₀.R →+* M}
  (hε : η[A.X].left = specMapOfRingHom ε ≫ C₀.ι) {o : C₀.R →ₐ[M] AlgNumbers} (h1 : RepresentsPoint2 C₀ 1 o)
  (h2 : ∀ a, o a = algebraMap M AlgNumbers (ε a))
include hε h2

theorem exists_local_quotient_coordinates : ∃ F H : Fin C₀.n → C.R ⊗[M] C.R, ForLargePrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 →
    ∀ P P' w w', RepresentsPoint2 C P w → RepresentsPoint2 C P' w' → IntegralCoordinatesClose C.x e r w w' → ∃ u, RepresentsPoint2 C₀ (P / P') u ∧ ∀ l,
      ‖e (productMap w w' (F l)) - 1‖ ≤ r ∧ (e (u (C₀.x l)) - e (o (C₀.x l))) *
        e (productMap w w' (F l)) = e (productMap w w' (H l)) := by
  obtain ⟨f, g, k, h3, h4⟩ := exists_div_coordinate_formulas C C₀ hε
  refine ⟨fun l => f ^ k (C₀.x l),
    fun l => g (C₀.x l) - algebraMap M _ (ε (C₀.x l)) * f ^ k (C₀.x l),
    ((eventually_tensor_difference_bounds C.x C.gen f).conj2 (ForLargePrimes.all fun l => eventually_tensor_difference_bounds C.x C.gen (f ^ k (C₀.x l)))).mono
      fun p _ e h r hrZeroCond r1 P P' w w' k1_2 k2 hLower8 => ?_⟩
  have h5 := (h.1 r hrZeroCond _ _ _ _ (hLower8.refl2 hrZeroCond) hLower8.symm).2.1
  obtain ⟨u, h6, h7⟩ := h4 P P' w w' k1_2 k2 fun h0 => by
    rw [h0, h3, map_zero, map_one, zero_sub, norm_neg, norm_one] at h5
    exact h5.not_gt r1
  refine ⟨u, h6, fun l => ⟨?_, ?_⟩⟩
  · have := (h.2 l r hrZeroCond _ _ _ _ (hLower8.refl2 hrZeroCond) hLower8.symm).2.1
    rwa [map_pow (productMap w w), h3, one_pow, map_one] at this
  · rw [map_sub, map_mul, AlgHom.commutes, ← h2, ← h7, ← map_sub, ← map_mul, sub_mul]

include h1

theorem eventually_div_close_to_one : ForLargePrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w', RepresentsPoint2 C P w → RepresentsPoint2 C P' w' →
    IntegralCoordinatesClose C.x e r w w' → ∃ u, RepresentsPoint2 C₀ (P / P') u ∧ IntegralCoordinatesClose C₀.x e r u o := by
  obtain ⟨F, H, h3⟩ := exists_local_quotient_coordinates C hε h2
  refine (h3.conj2 ((ForLargePrimes.all fun l => eventually_tensor_difference_bounds C.x C.gen (H l)).conj2
    (ForLargePrimes.all fun l => eventually_norm_base_le_one (ε (C₀.x l))))).mono fun p _ e h r hrZeroCond r1 P P' w w' k1_2 k2 hLower8 => ?_
  obtain ⟨u, h4, h5⟩ := h.1 r hrZeroCond r1 P P' w w' k1_2 k2 hLower8
  obtain ⟨u', h6, h7⟩ := h.1 r hrZeroCond r1 P P w w k1_2 k1_2 (hLower8.refl2 hrZeroCond)
  obtain rfl := h1.unique2 (div_self' P ▸ h6)
  have hAuxBound : ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l))‖ ≤ r := fun l => by
    have hFirstTerm := (h.2.1 l r hrZeroCond _ _ _ _ (hLower8.refl2 hrZeroCond) hLower8.symm).2.1
    have hMulLe18 : ‖e (productMap w w' (F l))‖ = 1 := by
      rw [norm_eq_of_norm_sub_lt (a := (1 : PadicAlgCl p))
        (by rw [norm_sub_rev, norm_one]; exact (h5 l).1.trans_lt r1), norm_one]
    rwa [← (h7 l).2, sub_self, zero_mul, sub_zero, ← (h5 l).2, norm_mul, hMulLe18,
      _root_.mul_one] at hFirstTerm
  have hGrowth : ∀ l, ‖e (o (C₀.x l))‖ ≤ 1 := fun l => (h2 _).symm ▸ h.2.2 l
  exact ⟨u, h4, fun l => by simpa using val_add_le ((hAuxBound l).trans r1.le) (hGrowth l), hGrowth, hAuxBound⟩

omit C in
theorem eventually_div_quadratic_error : ForLargePrimes fun _ _ e => ∀ r, 0 ≤ r → r < 1 → ∀ P P' w w' u, RepresentsPoint2 C₀ P w →
    RepresentsPoint2 C₀ P' w' → RepresentsPoint2 C₀ (P / P') u → IntegralCoordinatesClose C₀.x e r w o → IntegralCoordinatesClose C₀.x e r w' o →
    IntegralCoordinatesClose C₀.x e r u o → ∀ l, ‖e (u (C₀.x l)) - e (o (C₀.x l)) -
      (e (w (C₀.x l)) - e (w' (C₀.x l)))‖ ≤ r * r := by
  obtain ⟨F, H, h3⟩ := exists_local_quotient_coordinates C₀ hε h2
  refine (h3.conj2 (ForLargePrimes.all fun l => eventually_tensor_difference_bounds C₀.x C₀.gen (H l))).mono
    fun p _ e h r hrZeroCond r1 P P' w w' u k1_2 k2 hLower8 hFirstTerm hMulLe18 hLeMulL l => ?_
  obtain ⟨_, a1, a2⟩ := h.1 r hrZeroCond r1 P P' w w' k1_2 k2 (hFirstTerm.trans hMulLe18.symm)
  obtain ⟨_, b1, b2⟩ := h.1 r hrZeroCond r1 P 1 w o k1_2 h1 hFirstTerm
  obtain ⟨_, c1, c2⟩ := h.1 r hrZeroCond r1 P' 1 w' o k2 h1 hMulLe18
  obtain ⟨_, d1, d2⟩ := h.1 r hrZeroCond r1 P' P' w' w' k2 k2 (hMulLe18.refl2 hrZeroCond)
  obtain rfl := hLower8.unique2 a1
  obtain rfl := k1_2.unique2 (div_one P ▸ b1)
  obtain rfl := k2.unique2 (div_one P' ▸ c1)
  obtain rfl := h1.unique2 (div_self' P' ▸ d1)
  have s1 := (h.2 l r hrZeroCond _ _ _ _ hFirstTerm hMulLe18).2.2
  have s2 := (h.2 l r hrZeroCond _ _ _ _ hMulLe18 hMulLe18).2.2
  convert norm_sub_le_of_le3 (val_add_le (norm_sub_le_of_le3 (norm_sub_le_of_le3 s1 s2) (mul_le' (hLeMulL.sub l) (a2 l).1))
    (mul_le' (hFirstTerm.sub l) (b2 l).1)) (mul_le' (hMulLe18.sub l) (c2 l).1) using 2
  linear_combination (a2 l).2 - (b2 l).2 + (c2 l).2 - (d2 l).2

omit C in
theorem eventually_torsion_near_one_eq_one : ForLargePrimes fun p _ e => ∀ Q u, RepresentsPoint2 C₀ Q u → ∀ r < 1, IntegralCoordinatesClose C₀.x e r u o →
    ∀ N : ℕ, N.Coprime p → Q ^ N = 1 → Q = 1 := by
  refine ((eventually_div_close_to_one C₀ hε h1 h2).conj2 (eventually_div_quadratic_error hε h1 h2)).mono
    fun p hp e h Q u k1_2 r₀ r1 k2 N hN hQ => ?_
  obtain ⟨r, hr⟩ : ∃ r, r = ‖fun l => e (u (C₀.x l)) - e (o (C₀.x l))‖ := ⟨_, rfl⟩
  have hrZeroCond : 0 ≤ r := hr ▸ norm_nonneg _
  have r2 : r < 1 := hr ▸ (pi_norm_lt_iff one_pos).2 fun l => (k2.sub l).trans_lt r1
  have hLower8 : IntegralCoordinatesClose C₀.x e r u o := ⟨k2.left, k2.right, fun l => hr ▸ norm_le_pi_norm
    (fun l => e (u (C₀.x l)) - e (o (C₀.x l))) l⟩
  have key : ∀ n : ℕ, ∃ v, RepresentsPoint2 C₀ (Q⁻¹ ^ n) v ∧ IntegralCoordinatesClose C₀.x e r v o ∧ ∀ l,
      ‖e (v (C₀.x l)) - e (o (C₀.x l)) + n * (e (u (C₀.x l)) - e (o (C₀.x l)))‖ ≤ r * r := by
    intro n
    induction n with
    | zero => exact ⟨o, h1, hLower8.symm.refl2 hrZeroCond, fun l => by simpa using mul_nonneg hrZeroCond hrZeroCond⟩
    | succ n ih =>
      obtain ⟨v, a1, a2, a3⟩ := ih
      obtain ⟨v', b1, b2⟩ := h.1 r hrZeroCond r2 _ _ _ _ a1 k1_2 (a2.trans hLower8.symm)
      refine ⟨v', by rwa [pow_succ, ← div_eq_mul_inv], b2, fun l => ?_⟩
      convert val_add_le (h.2 r hrZeroCond r2 _ _ _ _ _ a1 k1_2 b1 a2 hLower8 b2 l) (a3 l) using 2
      push_cast
      ring
  obtain ⟨v, a1, -, a3⟩ := key N
  rw [inv_pow, hQ, inv_one] at a1
  obtain rfl := h1.unique2 a1
  have hN' : ‖(N : PadicAlgCl p)‖ = 1 := (IsUltrametricDist.norm_natCast_le_one _ _).antisymm
    (not_lt.1 fun k => hp.out.coprime_iff_not_dvd.1 hN.symm (norm_nat_cast_lt_one_iff_dvd.1 k))
  have h3 : r ≤ r * r := hr.trans_le ((pi_norm_le_iff_of_nonneg (mul_nonneg hrZeroCond hrZeroCond)).2 fun l => by
    simpa [hN'] using a3 l)
  have h4 : r = 0 := by nlinarith
  exact k1_2.eq h1 fun l => e.injective (sub_eq_zero.1 (norm_le_zero_iff.1 (h4 ▸ hLower8.sub l)))

omit C hε h1 h2 in
theorem eventually_inertia_fixes_torsion : EventualPrimeToPTorsionInvariance := by
  intro M _ A
  obtain ⟨J, _, C, hC⟩ := exists_finite_affine_chart_cover A.X.hom
  obtain ⟨j₀, ε, hε⟩ := exists_identity_chart C hC
  obtain ⟨o, h1, h2⟩ := exists_identity_coordinates hε
  obtain ⟨m, hm⟩ := ((eventually_exists_integral_chart C hC).conj2 ((ForLargePrimes.all fun j => eventually_div_close_to_one (C j) hε h1 h2).conj2
    (eventually_torsion_near_one_eq_one hε h1 h2))).exists
  refine ⟨m, fun p _ e hp N hN ψ hψ hI P hP => ?_⟩
  obtain ⟨k1_2, k2, hLower8⟩ := hm p hp e
  obtain ⟨j, w, a1, a2⟩ := k1_2 P
  obtain ⟨w', b1, b2⟩ := a1.act2 ⟨ψ, hψ⟩
  have c1 : ∀ l, ‖e (w' ((C j).x l)) - e (w ((C j).x l))‖ < 1 := fun l => by
    simpa [b2] using hI _ (a2 l)
  have c2 := (pi_norm_lt_iff one_pos).2 c1
  obtain ⟨u, d1, d2⟩ := k2 j _ (norm_nonneg _) c2 _ _ _ _ b1 a1
    ⟨fun l => by simpa using val_add_le (c1 l).le (a2 l), a2, norm_le_pi_norm
      fun l => e (w' ((C j).x l)) - e (w ((C j).x l))⟩
  exact (GeometricPointAction.point_relation_iff_action_eq ⟨ψ, hψ⟩).2 (div_eq_one.1 (hLower8 _ u d1 _ c2 d2 N hN
    (by rw [div_pow, ← map_pow, hP, map_one, div_one])))

end AbelianVarietyArithmetic.TorsionInertia
