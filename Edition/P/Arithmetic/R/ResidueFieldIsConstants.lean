/- Reading edition
Shows each integral element is congruent modulo a place to some constant, by factoring a
polynomial relation into linear factors and picking a root factor of positive order.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical IntermediateField IntermediateField.algebraAdjoinAdjoin
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (P : Place5 k F)

private theorem exists_root_factor_ge_one (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    {a : F} (ha : P.OrderAtLeast3 0 a) (s : Multiset k)
    (h : P.OrderAtLeast3 1 (s.map fun r => a - algebraMap k F r).prod) :
    ∃ r ∈ s, P.OrderAtLeast3 1 (a - algebraMap k F r) := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    simp only [Multiset.map_zero, Multiset.prod_zero] at h
    rcases h with h | h
    · exact one_ne_zero h
    · rw [P.order_one13 hM] at h
      omega
  | cons r s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at h
    by_cases hr : P.OrderAtLeast3 1 (a - algebraMap k F r)
    · exact ⟨r, Multiset.mem_cons_self r s, hr⟩
    obtain ⟨r', hRPrimeMem, hr'⟩ := ih (by
      set Q := (s.map fun r => a - algebraMap k F r).prod
      have h0 : a - algebraMap k F r ≠ 0 := fun h0 => hr (Or.inl h0)
      have hJointZero : P.order3 (a - algebraMap k F r) = 0 := by
        have h1 : P.OrderAtLeast3 0 (a - algebraMap k F r) := P.bounded_sub8 hM hA ha (P.ordGe_zero_algebraMap hC r)
        rw [P.upperTail_iff_of_ne_zero h0] at h1
        have h2 : ¬ (1 ≤ P.order3 (a - algebraMap k F r)) := fun h2 => hr (Or.inr h2)
        omega
      by_cases hQ : Q = 0
      · exact Or.inl hQ
      rcases h with h | h
      · exact absurd h (mul_ne_zero h0 hQ)
      · rw [hM k F P _ _ h0 hQ, hJointZero, zero_add] at h
        exact Or.inr h)
    exact ⟨r', Multiset.mem_cons_of_mem hRPrimeMem, hr'⟩

private theorem exists_constant_sub_order_at_least_one (hN : NonconstantFiniteExtension) (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (hR : memRingIffUpperTail) {a : F} (ha : P.OrderAtLeast3 0 a) : ∃ c : k, P.OrderAtLeast3 1 (a - algebraMap k F c) := by
  by_cases hconst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hconst
    exact ⟨c, Or.inl (sub_self _)⟩
  push Not at hconst
  have hk : IsAlgClosed k := (inferInstance : IsCurveFunctionField k F).isAlgClosed2
  have : FiniteDimensional k⟮a⟯ F := (hN k F a hconst).2
  obtain ⟨b, hb⟩ : ∃ b : F, b ∉ P.R := by
    by_contra hAllMem8
    push Not at hAllMem8
    exact P.ne_top (eq_top_iff.mpr fun x _ => hAllMem8 x)
  have hbNe : b ≠ 0 := fun h => hb (h ▸ P.R.zero_mem)
  have hJointNeg : P.order3 b < 0 := by
    have h1 : ¬ P.OrderAtLeast3 0 b := fun h1 => hb ((hR k F P b).mpr h1)
    rw [P.upperTail_iff_of_ne_zero hbNe] at h1
    omega
  set t := b⁻¹ with ht
  have htNe : t ≠ 0 := inv_ne_zero hbNe
  have hOrderGeOne : 1 ≤ P.order3 t := by
    rw [P.valuation_order_inv hM hbNe]
    omega
  have htbInv : t * b = 1 := inv_mul_cancel₀ hbNe
  let S := Algebra.adjoin k ({a} : Set F)
  let ringSubalg : Subalgebra k F := { P.R.toSubring.toSubsemiring with algebraMap_mem' := P.algebraMapMem }
  have hSR : S ≤ ringSubalg := Algebra.adjoin_le (Set.singleton_subset_iff.mpr ((hR k F P a).mpr ha))
  have hSTail : ∀ s : S, P.OrderAtLeast3 0 (s : F) := fun s => (hR k F P s).mp (hSR s.2)
  have hBAlgebraic : IsAlgebraic S b :=
    (IsFractionRing.isAlgebraic_iff S k⟮a⟯ F).mpr (Algebra.IsAlgebraic.isAlgebraic b)
  obtain ⟨p, hp0, hpb⟩ := hBAlgebraic
  set n := p.natDegree
  have hsum : aeval b p = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * b ^ i := by
    rw [aeval_eq_sum_range]
    rfl
  have hLeadEq : (p.leadingCoeff : F) =
      -∑ i ∈ Finset.range n, (p.coeff i : F) * t ^ (n - i) := by
    have h0 : t ^ n * aeval b p = 0 := by rw [hpb, mul_zero]
    rw [hsum, Finset.mul_sum, Finset.sum_range_succ] at h0
    have hTermEq : ∀ i ∈ Finset.range n,
        t ^ n * ((p.coeff i : F) * b ^ i) = (p.coeff i : F) * t ^ (n - i) := by
      intro i hi
      have hiLe3 : i ≤ n := (Finset.mem_range.mp hi).le
      have : t ^ n = t ^ (n - i) * t ^ i := by rw [← pow_add, Nat.sub_add_cancel hiLe3]
      rw [this]
      calc t ^ (n - i) * t ^ i * ((p.coeff i : F) * b ^ i)
          = (p.coeff i : F) * t ^ (n - i) * (t * b) ^ i := by ring
        _ = (p.coeff i : F) * t ^ (n - i) := by rw [htbInv, one_pow, mul_one]
    rw [Finset.sum_congr rfl hTermEq] at h0
    have hlast : t ^ n * ((p.coeff n : F) * b ^ n) = (p.leadingCoeff : F) := by
      calc t ^ n * ((p.coeff n : F) * b ^ n) = (p.coeff n : F) * (t * b) ^ n := by ring
        _ = (p.leadingCoeff : F) := by rw [htbInv, one_pow, mul_one]; rfl
    rw [hlast] at h0
    linear_combination h0
  have hlc : P.OrderAtLeast3 1 (p.leadingCoeff : F) := by
    rw [hLeadEq]
    refine P.bounded_neg7 hM (P.bounded_sum27 hA _ 1 _ fun i hi => ?_)
    have hiLe3 : 1 ≤ n - i := by have := Finset.mem_range.mp hi; omega
    have htp : P.OrderAtLeast3 1 (t ^ (n - i)) := by
      refine Or.inr ?_
      rw [P.order_pow18 hM htNe]
      have : (1 : ℤ) ≤ (n - i : ℕ) := by exact_mod_cast hiLe3
      nlinarith
    simpa using P.bounded_mul67 hM (hSTail (p.coeff i)) htp
  have hLeadMem : (p.leadingCoeff : F) ∈ (aeval (R := k) a).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact p.leadingCoeff.2
  obtain ⟨g, hg⟩ := hLeadMem
  have hLeadNe : (p.leadingCoeff : F) ≠ 0 := by
    intro h
    exact hp0 (leadingCoeff_eq_zero.mp (Subtype.ext h))
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hLeadNe (by rw [← hg]; simp)
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := g))
  have hga : aeval a g = algebraMap k F g.leadingCoeff *
      (g.roots.map fun r => a - algebraMap k F r).prod := by
    conv_lhs => rw [← hfac]
    rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun r _ => ?_
    simp
  have hProdTail : P.OrderAtLeast3 1 (g.roots.map fun r => a - algebraMap k F r).prod := by
    have h1 : P.OrderAtLeast3 1 (aeval a g) := by
      rw [show (aeval a g : F) = (p.leadingCoeff : F) from hg]
      exact hlc
    rw [hga] at h1
    set Q := (g.roots.map fun r => a - algebraMap k F r).prod
    by_cases hQ : Q = 0
    · exact Or.inl hQ
    rcases h1 with h1 | h1
    · exact absurd h1 (mul_ne_zero ((_root_.map_ne_zero _).mpr (leadingCoeff_ne_zero.mpr hg0)) hQ)
    · rw [P.order_const_mul hM hC (leadingCoeff_ne_zero.mpr hg0)] at h1
      exact Or.inr h1
  obtain ⟨r, -, hr⟩ := exists_root_factor_ge_one P hM hA hC ha _ hProdTail
  exact ⟨r, hr⟩

theorem residue_constant_exists : ResidueApproximationStep := by
  intro _ hN hM hA hC hR k F _ _ _ _ P a ha
  have h : ∃ c : k, P.OrderAtLeast3 1 (a - algebraMap k F c) := exists_constant_sub_order_at_least_one P hN hM hA hC hR ha
  simp only [Place5.val, h, dite_true]
  exact Classical.choose_spec h

end ArithmeticCore.ValuedFunctionFields
