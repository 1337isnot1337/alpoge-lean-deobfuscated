/- Reading edition
Proves that a Lie algebra automorphism over an ultrametric algebraically closed field
whose entries are close to the identity lies in U, and that U over ℂ sits inside the
standard group.
-/

import P.PureShimura.U.UltrametricUnipotentNeighbourhood
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.T.TorsionFreeEigenvalueGroupMembership
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.B
open Matrix
open IsNilpotent (exp exp_eq_sum exp_add_of_commute exp_zero)
open L (harm)
open Lie (isAutomorphismMatrix)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 ad_mulVec_of_mem adCentralizer_mul_comm)
open IsUltrametricDist
variable {n : ℕ} {L : LieLattice2 n}
theorem mem_U_of_close_to_identity (hAlgebra2 : FiniteGrowthAlgebra.JordanSl2Decomposition) (coordStepRel_spec : EffectiveTorusFromUnipotents) (hk : (killingMatrix2 L ℚ).det ≠ 0) {F : Type} [NormedField F] [IsUltrametricDist F] [IsAlgClosed F]
    [CharZero F] {g : SquareMatrix n F} (a : isAutomorphismMatrix L g) {r : ℝ} (hrZeroCond : 0 ≤ r) (hr : ∀ l : ℕ, (l + 1).Prime → r ^ l < ‖(l + 1 : F)‖)
    (h : ∀ i j, ‖(g - 1) i j‖ ≤ r) : g ∈ U L F := by
  have r1 : r < 1 := ((pow_one r).symm.trans_lt (hr 1 Nat.prime_two)).trans_le (by
    rw [← Nat.cast_succ]; exact norm_natCast_le_one F _)
  have n1 : ∀ u : F, ‖u - 1‖ ≤ r → ‖u‖ = 1 := fun u e => by
    have := norm_add_eq_max_of_norm_ne_norm (x := u - 1) (y := 1) (by rw [norm_one]; exact (e.trans_lt r1).ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (e.trans r1.le)] at this
  let Γ : Subgroup Fˣ :=
    { carrier := {u | ‖u.1 - 1‖ ≤ r}
      one_mem' := by simpa using hrZeroCond
      mul_mem' := fun {u v} a b => by
        rw [Set.mem_setOf_eq, Units.val_mul, show u.1 * v.1 - 1 = u.1 * (v.1 - 1) + (u.1 - 1) by ring]
        exact (norm_add_le_max _ _).trans (max_le (by rw [norm_mul, n1 _ a, one_mul]; exact b) a)
      inv_mem' := fun {u} a => by
        rw [Set.mem_setOf_eq, ← one_mul ‖_‖, ← n1 _ a, ← norm_mul, mul_sub, Units.mul_inv, mul_one, norm_sub_rev]
        exact a }
  haveI : IsMulTorsionFree Γ := .of_not_isOfFinOrder fun b hbNeOne hFinOrder => by
    obtain ⟨l, l1, hLDvdOrder⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 hbNeOne)
    have o := IsPrimitiveRoot.orderOf (b ^ (orderOf b / l))
    rw [orderOf_pow_orderOf_div hFinOrder.orderOf_pos.ne' hLDvdOrder] at o
    generalize b ^ (orderOf b / l) = c at o
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero l1.ne_zero
    refine (hr l l1).not_ge ?_
    rw [← (o.map_of_injective (f := (Units.coeHom F).comp Γ.subtype)
      (Units.val_injective.comp Subtype.val_injective)).prod_one_sub_pow_eq_order, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => r) (fun _ _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
    rw [← map_pow, norm_sub_rev]
    exact (c ^ (i + 1)).2
  obtain ⟨s, e, -, -, s1, s2, -, e1, rfl, e2, -⟩ := hAlgebra2 n L F hk g a
  refine mul_mem (mem_U_of_torsionFree_eigenvalues coordStepRel_spec hk s1.2 s2.iSup_eigenspace_eq_top Γ fun μ ⟨v, o, c⟩ => ?_) (exp_ad_mem_unipotent e1)
  obtain ⟨k, hNotZero, hSuccZero⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => ad L F e ^ k *ᵥ v = 0)
    (by rwa [pow_zero, one_mulVec]) (e1.imp fun k z => by rw [z, zero_mulVec])
  have c' : s *ᵥ ad L F e ^ k *ᵥ v = μ • ad L F e ^ k *ᵥ v := by
    rw [mulVec_mulVec, intertwine_pow2 ((s1.2 e).trans (by rw [e2])), ← mulVec_mulVec, c, mulVec_smul]
  rw [pow_succ', ← mulVec_mulVec] at hSuccZero
  generalize ad L F e ^ k *ᵥ v = w at hNotZero hSuccZero c'
  have t := intertwine_exp (A := (0 : SquareMatrix 1 F)) (W := replicateCol (Fin 1) w) .zero e1 (by
    rw [Matrix.mul_zero, ← replicateCol_mulVec, hSuccZero, replicateCol_zero])
  rw [exp_zero, Matrix.mul_one, ← replicateCol_mulVec, replicateCol_inj] at t
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hNotZero
  haveI : Nonempty (Fin n) := ⟨j⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖w i‖
  have b : ‖∑ j, (s * exp (ad L F e) - 1) i j * w j‖ ≤ r * ‖w i‖ := norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ =>
    (norm_mul _ _).trans_le (mul_le_mul (h i j) (hi j) (norm_nonneg _) hrZeroCond)
  replace b : ‖((s * exp (ad L F e) - 1) *ᵥ w) i‖ ≤ r * ‖w i‖ := b
  rw [sub_mulVec, ← mulVec_mulVec, ← t, c', one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ← sub_one_mul, norm_mul] at b
  have b' := le_of_mul_le_mul_right b ((norm_pos_iff.2 hj).trans_le (hi j))
  exact ⟨⟨.mk0 μ (norm_ne_zero_iff.1 ((n1 _ b').trans_ne one_ne_zero)), b'⟩, rfl⟩
theorem U_le_group_of_std (hkLe3 : EffectiveAutomorphismFiniteIndex) {l : ℕ} {H : Transfer4.WeightedLieData n l} (σ : FiniteGrowthAlgebra.Std H) : U H.L ℂ ≤ FiniteGrowthAlgebra.G H ⊤ ⊤ := fun _ =>
  unipotent_induction2 (P := (· ∈ FiniteGrowthAlgebra.G H ⊤ ⊤)) (one_mem _) (fun x a => by
    obtain ⟨N, hNPos, h, -⟩ := hkLe3 n l H σ
    have b : IsNilpotent (ad H.L ℂ ((N : ℂ)⁻¹ • x)) := by rw [PureShimura2.L.ad_smul]; exact a.smul _
    have := (h _ (isAutomorphism_exp_ad b)).1
    rwa [← exp_nsmul_eq_pow b, PureShimura2.L.ad_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 hNPos.ne')] at this)
    fun _ _ _ _ => mul_mem
end PureShimura2.LatticeModel.B
