/- Reading edition
Shows that elements with monic Laurent poles of orders a and a+1 satisfy a nontrivial
polynomial relation, hence give bounded degree parameters generating the field.
-/

import P.Curves.L.LaurentDerivativeDifferentials
import P.Curves.B.BoundedDegreeParameterFramework

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open Module IntermediateField Polynomial
open MilnorWood2.Genus2 (IsMonicPole)
open scoped LaurentSeries

namespace monic_pole_degree_bound
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem ne_zero_and_order_eq_of_monic_pole {k : ℕ} {f : K⸨X⸩} (h : IsMonicPole k f) : f ≠ 0 ∧ f.order = -(k : ℤ) := by
  have h1 : f.coeff (-(k : ℤ)) ≠ 0 := by rw [h.1]; exact one_ne_zero
  have h0 : f ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero h1
  refine ⟨h0, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h1) (not_lt.1 fun hlt => h0 ?_)⟩
  exact HahnSeries.coeff_order_eq_zero.1 (h.2 _ hlt)

theorem exists_nonzero_bivariate_sum_eq_zero (j : L →ₐ[K] K⸨X⸩) {a b : ℕ} {y z : L} (hy : IsMonicPole a (j y)) (hz : IsMonicPole b (j z))
    (hA : ∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) :
    ∃ (D : ℕ) (g : Fin D × Fin (a + 1) → K), g ≠ 0 ∧ evalBivariateSum2 y z g = 0 := by
  obtain ⟨hyNe7, hOrder22⟩ := ne_zero_and_order_eq_of_monic_pole hy
  obtain ⟨z0, hzSpec⟩ := ne_zero_and_order_eq_of_monic_pole hz
  set D := a * b + 2 with hD
  let v : Fin D × Fin (a + 1) → Fin (a * D + a * b + 1) → K := fun i n =>
    (j (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))).coeff (-((n : ℕ) : ℤ))
  have dep : ¬ LinearIndependent K v := fun h => by
    have := h.fintype_card_le_finrank
    simp only [Fintype.card_prod, Fintype.card_fin, finrank_fintype_fun_eq_card] at this
    nlinarith
  obtain ⟨g, hg, i0, hgNeZero⟩ := Fintype.not_linearIndependent_iff.1 dep
  refine ⟨D, g, fun h => hgNeZero (congrFun h i0), ?_⟩
  have hc : ∀ n : ℤ, (j (evalBivariateSum2 y z g)).coeff n = ∑ i, g i * (j (y ^ (i.1 : ℕ) * z ^ (i.2 : ℕ))).coeff n := by
    intro n
    rw [evalBivariateSum2, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, j.commutes, jacobian_deriv_bounds_proof.algebraMap_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  have hmem : evalBivariateSum2 y z g ∈ Algebra.adjoin K {y, z} := Subalgebra.sum_mem _ fun i _ =>
    mul_mem (Subalgebra.algebraMap_mem _ _) (mul_mem (pow_mem (Algebra.subset_adjoin (by simp)) _)
      (pow_mem (Algebra.subset_adjoin (by simp)) _))
  have ho := hA _ hmem
  refine (map_eq_zero_iff j j.toRingHom.injective).1 (HahnSeries.coeff_order_eq_zero.1 ?_)
  generalize (j (evalBivariateSum2 y z g)).order = n at ho ⊢
  rw [hc]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
  by_cases hm : m < a * D + a * b + 1
  · have := congrFun hg ⟨m, hm⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] using this
  · refine Finset.sum_eq_zero fun i _ => ?_
    rw [HahnSeries.coeff_eq_zero_of_lt_order, mul_zero]
    rw [map_mul, map_pow, map_pow, HahnSeries.order_mul (pow_ne_zero _ hyNe7) (pow_ne_zero _ z0),
      HahnSeries.order_pow, HahnSeries.order_pow, hOrder22, hzSpec]
    have h1 : (i.1 : ℕ) * a ≤ D * a := Nat.mul_le_mul_right _ i.1.2.le
    have h2 : (i.2 : ℕ) * b ≤ a * b := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 i.2.2)
    have h3 : (i.1 : ℕ) * a + (i.2 : ℕ) * b < m := by rw [mul_comm D] at h1; omega
    have h4 : (((i.1 : ℕ) * a + (i.2 : ℕ) * b : ℕ) : ℤ) < m := by exact_mod_cast h3
    push_cast at h4
    simp only [nsmul_eq_mul]
    linarith

theorem degree_bound_of_monic_pole_generators (j : L →ₐ[K] K⸨X⸩) {a b : ℕ} {y z : L} (ha : 0 < a) (hy : IsMonicPole a (j y)) (hz : IsMonicPole b (j z))
    (hA : ∀ f ∈ Algebra.adjoin K {y, z}, (j f).order ≤ 0) (htop : K⟮y, z⟯ = ⊤) : IsBoundedDegreeParameter K y a := by
  obtain ⟨hyNe7, hOrder22⟩ := ne_zero_and_order_eq_of_monic_pole hy
  have tr : Transcendental K y := fun h => by
    have h1 := hA y⁻¹ (h.isIntegral.inv_mem (Algebra.subset_adjoin (by simp)))
    have h2 := HahnSeries.order_mul hyNe7 (inv_ne_zero hyNe7)
    rw [mul_inv_cancel₀ hyNe7, HahnSeries.order_one, hOrder22] at h2
    rw [map_inv₀] at h1
    omega
  obtain ⟨D, g, hg0, hg⟩ := exists_nonzero_bivariate_sum_eq_zero j hy hz hA
  let y' : K⟮y⟯ := AdjoinSimple.gen K y
  let p : Fin (a + 1) → K[X] := fun e => ∑ i : Fin D, monomial i (g (i, e))
  let Q : K⟮y⟯[X] := ∑ e : Fin (a + 1), monomial e (aeval y' (p e))
  have hQCoeffEq : ∀ e : Fin (a + 1), Q.coeff e = aeval y' (p e) := fun e => by
    simp only [Q, finsetSum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hpc : ∀ (e) (i : Fin D), (p e).coeff i = g (i, e) := fun e i => by
    simp only [p, finsetSum_coeff, coeff_monomial, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQNeZero : Q ≠ 0 := fun h => hg0 <| funext fun i => by
    have h1 := hQCoeffEq i.2
    rw [h, coeff_zero] at h1
    have h2 : aeval y (p i.2) = 0 := by
      rw [← AdjoinSimple.coe_aeval_gen_apply, ← h1]; rfl
    have h3 : p i.2 = 0 := by
      by_contra h4
      exact tr ⟨_, h4, h2⟩
    have h5 := hpc i.2 i.1
    rw [h3, coeff_zero] at h5
    exact h5.symm
  have hQz : aeval z Q = 0 := by
    rw [← hg, evalBivariateSum2, Fintype.sum_prod_type_right, map_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [aeval_monomial]
    change ((aeval y' (p e) : K⟮y⟯) : L) * _ = _
    rw [AdjoinSimple.coe_aeval_gen_apply, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_monomial, mul_assoc]
  have hQDegLe : Q.natDegree ≤ a := natDegree_sum_le_of_forall_le _ _ fun e _ =>
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.1 e.2)
  have hint : IsIntegral K⟮y⟯ z := IsAlgebraic.isIntegral ⟨Q, hQNeZero, hQz⟩
  have hAdjoinTop : K⟮y⟯⟮z⟯ = ⊤ := by
    rw [← restrictScalars_eq_top_iff (K := K), adjoin_simple_adjoin_simple, htop]
  have h1 := adjoin.finiteDimensional hint
  have h2 := adjoin.finrank hint
  rw [hAdjoinTop] at h1 h2
  refine ⟨tr, Module.Finite.equiv (topEquiv (F := K⟮y⟯) (E := L)).toLinearEquiv, ?_⟩
  rw [← finrank_top', h2]
  exact (natDegree_le_natDegree (minpoly.degree_le_of_ne_zero _ _ hQNeZero hQz)).trans hQDegLe

end monic_pole_degree_bound

theorem monic_pole_degree_bound : MonicPoleDegreeBound := by
  intro K L _ _ _ j k y z hk hy hz hA htop
  exact ⟨monic_pole_degree_bound.degree_bound_of_monic_pole_generators j hk hy hz hA htop, monic_pole_degree_bound.degree_bound_of_monic_pole_generators j k.succ_pos hz hy
    (by rwa [Set.pair_comm]) (by rwa [Set.pair_comm])⟩

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
