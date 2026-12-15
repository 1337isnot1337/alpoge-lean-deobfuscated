/- Reading edition
Proves that for nondegenerate Lie structures a positive factorial constant scales
eigenvector actions by powers of field elements, establishing the Jordan torus scaling
property.
-/

import P.PureShimura.U.UnipotentOrbitCardinalityBound
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.E.EffectiveAlgebraicGroupBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.UnipotentWeightBounds
open Matrix Polynomial PureShimura2.L PureShimura2.FiniteGrowthAlgebra.evalSup
open IsNilpotent (exp)
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K] {A X Y : SquareMatrix n K} {x e h t : Vec2 n K} {a : K}
variable {s : Finset ℤ} {O : Finset (Vec2 n K)} {χ ψ : Vec2 n K → ℤ}
theorem jordan_torus_scaling : EffectiveTorusFromUnipotents := by
  refine fun n L u => ⟨_, Nat.factorial_pos ((n + 1) ^ n), fun K _ _ h z z0 ⟨s, hs⟩ => ?_⟩
  classical
  replace u : (killingMatrix2 L K).det ≠ 0 := by
    rw [show killingMatrix2 L K = (Rat.castHom K).mapMatrix (killingMatrix2 L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← RingHom.map_det]
    exact (_root_.map_ne_zero _).2 u
  replace hs : PortIndex L s h := by
    rw [← aeval_map_algebraMap K] at hs
    simpa [PortIndex, Lagrange.nodal, Polynomial.map_prod] using hs
  have it : ∀ t, (∃ w ∈ U L K, w *ᵥ h = t) → PortIndex L s t := by
    rintro _ ⟨w, hWidthBound, rfl⟩
    obtain ⟨a, ⟨w', -, j⟩, -⟩ := unipotentSubmonoid_props hWidthBound
    rw [PortIndex, ← mul_one (aeval _ _), ← j, ← mul_assoc, ← mul_aeval_eq_aeval_mul_of_intertwines (a h), hs, mul_zero, zero_mul]
  obtain ⟨O, ⟨hOCondition, hOAux, hOConstraint⟩, hCardMaximal⟩ := Set.Finite.exists_maximalFor' Finset.card
    {O : Finset (Vec2 n K) | h ∈ O ∧ (∀ t ∈ O, LaurentPoly L O 0 t) ∧ ∀ t ∈ O, ∃ w ∈ U L K, w *ᵥ h = t}
    ((Set.finite_Iic _).subset (Set.forall_mem_image.2 fun O m => bound u (fun t a => it t (m.2.2 t a)) m.2.1 m.2.2))
    ⟨{h}, by simp, by simp [LaurentPoly, ad_mulVec_self], by simpa using ⟨1, one_mem _, one_mulVec h⟩⟩
  have i := fun t a => it t (hOConstraint t a)
  obtain ⟨q, hq⟩ := Nat.dvd_factorial (Finset.card_pos.2 ⟨h, hOCondition⟩) (bound u i hOAux hOConstraint)
  have D : ∀ (j : ℤ) χ x, LaurentPoly L O χ x → ∀ t ∈ O, toPoint2 L s (fun i => z ^ (j * i)) t *ᵥ x = z ^ (j * χ t) • x :=
    fun j χ x v t m => (i t m).toPoint2 (v t m) _
  have hCharSumZero : ∀ χ x, LaurentPoly L O χ x → x ≠ 0 → ∑ t ∈ O, χ t = 0 := fun χ x v x0 => by_contra fun ne => by
    obtain ⟨t, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨r, r1, k, hkCondition, hkAux, r2⟩ := exists_coroot_reflection_of_weight_ne_zero u i hOAux v m z
    obtain ⟨-, ⟨r', -, j⟩, -⟩ := unipotentSubmonoid_props r1
    have st : ∀ t ∈ O, r *ᵥ t ∈ O := fun t m => by_contra fun n => by
      have c : ∀ t' ∈ O, ad L K t' *ᵥ r *ᵥ t = 0 := fun t' m' => by
        rw [r2 t m, mulVec_sub, mulVec_smul, hOAux t m t' m', hkCondition t' m']
        simp
      have := hCardMaximal (j := insert (r *ᵥ t) O) ⟨Finset.mem_insert_of_mem hOCondition, by
        simp only [LaurentPoly, Finset.forall_mem_insert, Pi.zero_apply, Int.cast_zero, zero_smul] at hOAux ⊢
        exact ⟨⟨ad_mulVec_self _, c⟩, fun t' m' => ⟨by rw [ad_mul_vec_antisymm, c t' m', neg_zero], hOAux t' m'⟩⟩,
        (Finset.forall_mem_insert _ _ _).2 ⟨(hOConstraint t m).elim fun w e => ⟨_, mul_mem r1 e.1, by rw [← mulVec_mulVec, e.2]⟩, hOConstraint⟩⟩
        (Finset.card_le_card (Finset.subset_insert _ _))
      rw [Finset.card_insert_of_notMem n] at this
      omega
    have inj : Function.Injective r.mulVec := mulVec_injective_iff_isUnit.2 (.of_mul_eq_one _ j)
    have := Finset.sum_image (s := O) (f := id) inj.injOn
    rw [Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 st) (Finset.card_image_of_injective _ inj).ge,
      Finset.sum_congr rfl (show ∀ t ∈ O, id (r *ᵥ t) = id t - _ from r2), Finset.sum_sub_distrib, ← Finset.sum_smul, eq_comm,
      sub_eq_self, ← Int.cast_sum] at this
    rw [(smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 ne), ad_zero, zero_mulVec] at hkAux
    exact smul_ne_zero two_ne_zero x0 hkAux.symm
  have aut : harm L (toPoint2 L s (fun i => z ^ (q * i)) h) := span_bounded_elements_eq_top i hOAux (LinearMap.eqLocus (mulLeftLin _ (adLinear L K)) (rightMulAction2 _ (hP5 _ (adLinear L K))))
    fun χ x v => ext_of_forall i hOAux fun ψ y v' => by
      rw [leftMulOp_apply, rightMulOp_apply, precompOp_apply, ← ad_eq_ad_linear, ← ad_eq_ad_linear, ← mulVec_mulVec, ← mulVec_mulVec, D _ _ _ (v.monoElt v') h hOCondition, D _ _ _ v h hOCondition,
        D _ _ _ v' h hOCondition, ad_smul, mulVec_smul, smul_mulVec, smul_smul, Pi.add_apply, mul_add, zpow_add₀ z0, mul_comm]
  obtain ⟨τ, t1, t2⟩ := abelianProd (L := L) (O := O) (U L K) (fun t χ => z ^ (-q * χ t) * z ^ (q * χ h)) O fun t m => by
    obtain ⟨w, hWidthBound, rfl⟩ := hOConstraint t m
    obtain ⟨a, ⟨w', hwPrimeMem, j⟩, c⟩ := unipotentSubmonoid_props hWidthBound
    refine ⟨_, mul_mem (c _ (toPoint2 L s (fun i => z ^ (-q * i)) h) aut (ext_of_forall i hOAux fun χ x v => ?_)) hwPrimeMem, fun χ x v => ?_⟩
    · rw [← mulVec_mulVec, D _ _ _ v h hOCondition, mulVec_smul, D _ _ _ v h hOCondition, smul_smul, ← zpow_add₀ z0]
      simp
    · rw [mul_assoc _ w, show w * toPoint2 L s _ h = toPoint2 L s _ (w *ᵥ h) * w from mul_aeval_eq_aeval_mul_of_intertwines (a h) _, mul_assoc, mul_assoc, j, mul_one,
        ← mulVec_mulVec, D _ _ _ v _ m, mulVec_smul, D _ _ _ v h hOCondition, smul_smul]
  refine ⟨τ, t1, fun x j e => ?_⟩
  rw [show τ = toPoint2 L s (fun i => z ^ ((O.card * q : ℕ) * i)) h from ext_of_forall i hOAux fun χ x v => ?_, hq]
  · exact hs.toPoint2 e _
  obtain rfl | x0 := eq_or_ne x 0
  · simp
  rw [t2 χ x v, D _ _ _ v h hOCondition, Finset.prod_mul_distrib, Finset.prod_const, ← _root_.zpow_natCast, ← _root_.zpow_mul,
    show ∏ t ∈ O, z ^ (-q * χ t) = z ^ ∑ t ∈ O, -q * χ t from ?_, ← Finset.mul_sum, hCharSumZero χ x v x0, mul_zero, zpow_zero, one_mul,
    Nat.cast_mul, mul_comm _ (O.card : ℤ), mul_assoc]
  exact O.induction_on (by simp) fun a T m ih => by rw [Finset.prod_insert m, Finset.sum_insert m, zpow_add₀ z0, ih]
end PureShimura2.LatticeModel.UnipotentWeightBounds
