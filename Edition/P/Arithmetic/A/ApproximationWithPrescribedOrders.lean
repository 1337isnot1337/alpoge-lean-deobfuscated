/- Reading edition
Computes degrees and values of finite sums of single-point divisors and builds functions
close to one on one finite set of places, highly divisible on another, and integral away
from a chosen place.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem orderAtLeast_self (P : Place5 k F) (a : F) : P.OrderAtLeast3 (P.order3 a) a := Or.inr le_rfl

private theorem degree_single5 (P : Place5 k F) (m : ℤ) :
    Divisor2.indexWeight (Finsupp.single P m : Divisor2 k F) = m := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

private theorem degree_sum_single2 [IsCurveFunctionField k F] (s : Finset (Place5 k F)) (c : Place5 k F → ℤ) :
    Divisor2.indexWeight (∑ P ∈ s, Finsupp.single P (c P) : Divisor2 k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [Divisor2.indexWeight]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Divisor2.degree_add3, degree_single5, ih]

private theorem sum_single_apply2 (s : Finset (Place5 k F)) (c : Place5 k F → ℤ) (R : Place5 k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : Divisor2 k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem exists_approximating_function [IsCurveFunctionField k F] (hDegreeBound30 : riemannRochLarge) (hI : memRRSpaceIff) (hM : OrderMul)
    (hC : orderConstZero) (Q : Place5 k F) (S T : Finset (Place5 k F)) (hNotMemS : Q ∉ S) (hNotMemT : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : Place5 k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.OrderAtLeast3 N (u - 1)) ∧ (∀ P ∈ T, P.OrderAtLeast3 (c P) u) ∧ ∀ P, P ≠ Q → P.OrderAtLeast3 0 u := by
  set g : ℤ := (genus2 k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have hCNonneg : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set pointDivisor : Divisor2 k F := Finsupp.single Q m with hSingleDef
  set supportDivisor : Divisor2 k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with hDLeSmallS
  set TruncatedDual : Divisor2 k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with hDual7
  have hPointEval : ∀ R, pointDivisor R = if R = Q then m else 0 := by
    intro R
    simp [pointDivisor, Finsupp.single_apply, eq_comm]
  have hSupportEval : ∀ R, supportDivisor R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    sum_single_apply2 S (fun _ => (N : ℤ)) R
  have hTailEval : ∀ R, TruncatedDual R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    sum_single_apply2 T (fun P => (c P : ℤ)) R
  have hLeftNonneg : ∀ R, 0 ≤ TruncatedDual R := fun R => by rw [hTailEval]; split_ifs <;> simp
  have hSupportNonneg : ∀ R, 0 ≤ supportDivisor R := fun R => by rw [hSupportEval]; split_ifs <;> simp
  have hPointDegree : pointDivisor.indexWeight = m := degree_single5 Q m
  have hSupportDegree : supportDivisor.indexWeight = K := by
    rw [hDLeSmallS, degree_sum_single2, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have hTailDegree : TruncatedDual.indexWeight = C := degree_sum_single2 T _
  have hPointDim := hDegreeBound30 k F pointDivisor (by rw [hPointDegree]; linarith)
  have f1 := hDegreeBound30 k F (pointDivisor - supportDivisor) (by rw [Divisor2.degree_sub, hPointDegree, hSupportDegree]; linarith)
  have f2 := hDegreeBound30 k F (pointDivisor - TruncatedDual) (by rw [Divisor2.degree_sub, hPointDegree, hTailDegree]; linarith)
  have hDiffDim := hDegreeBound30 k F (pointDivisor - supportDivisor - TruncatedDual) (by rw [Divisor2.degree_sub, Divisor2.degree_sub, hPointDegree, hSupportDegree, hTailDegree]; linarith)
  rw [hPointDegree] at hPointDim
  rw [Divisor2.degree_sub, hPointDegree, hSupportDegree] at f1
  rw [Divisor2.degree_sub, hPointDegree, hTailDegree] at f2
  rw [Divisor2.degree_sub, Divisor2.degree_sub, hPointDegree, hSupportDegree, hTailDegree] at hDiffDim
  have hPointDimPos : (0 : ℤ) < Module.finrank k (riemannRochSpace2 k pointDivisor) := by rw [hPointDim]; linarith
  have : FiniteDimensional k (riemannRochSpace2 k pointDivisor) := Module.finite_of_finrank_pos (by exact_mod_cast hPointDimPos)
  have hDiffDimPos : (0 : ℤ) < Module.finrank k (riemannRochSpace2 k (pointDivisor - supportDivisor)) := by rw [f1]; linarith
  have : FiniteDimensional k (riemannRochSpace2 k (pointDivisor - supportDivisor)) := Module.finite_of_finrank_pos (by exact_mod_cast hDiffDimPos)
  have pf2 : (0 : ℤ) < Module.finrank k (riemannRochSpace2 k (pointDivisor - TruncatedDual)) := by rw [f2]; linarith
  have : FiniteDimensional k (riemannRochSpace2 k (pointDivisor - TruncatedDual)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : riemannRochSpace2 k (pointDivisor - supportDivisor) ⊓ riemannRochSpace2 k (pointDivisor - TruncatedDual) = riemannRochSpace2 k (pointDivisor - supportDivisor - TruncatedDual) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (pointDivisor - supportDivisor - TruncatedDual) R = (pointDivisor - supportDivisor) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, hTailEval R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (pointDivisor - supportDivisor - TruncatedDual) R = (pointDivisor - TruncatedDual) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, hSupportEval R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.bounded_mono232 ?_ (h3 R), fun R => R.bounded_mono232 ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [hLeftNonneg R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [hSupportNonneg R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (riemannRochSpace2 k (pointDivisor - supportDivisor)) (riemannRochSpace2 k (pointDivisor - TruncatedDual))
  rw [hinf] at hsum
  have hSumCast := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at hSumCast
  have hle : riemannRochSpace2 k (pointDivisor - supportDivisor) ⊔ riemannRochSpace2 k (pointDivisor - TruncatedDual) ≤ riemannRochSpace2 k pointDivisor :=
    sup_le (riemann_roch_space_mono hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [hSupportNonneg R])
      (riemann_roch_space_mono hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [hLeftNonneg R])
  have heq : riemannRochSpace2 k (pointDivisor - supportDivisor) ⊔ riemannRochSpace2 k (pointDivisor - TruncatedDual) = riemannRochSpace2 k pointDivisor := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (riemannRochSpace2 k (pointDivisor - supportDivisor) ⊔ riemannRochSpace2 k (pointDivisor - TruncatedDual) : Submodule k F) : ℤ) =
        Module.finrank k (riemannRochSpace2 k pointDivisor) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ riemannRochSpace2 k pointDivisor := by
    refine riemann_roch_space_mono hI (fun R => ?_) (by simpa using const_mem_rrSpace_zero (F := F) hI hC (1 : k))
    rw [hPointEval]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => hNotMemS (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.bounded_neg7 hM (P.bounded_mono232 (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, hPointEval P, hSupportEval P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => hNotMemT (h ▸ hP)
    refine P.bounded_mono232 (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, hPointEval P, hTailEval P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.bounded_mono232 ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, hPointEval P, hPQ, ite_false]
    linarith [hLeftNonneg P]

theorem prescribed_pole_function_exists : orderFiniteSupport → HighDegreeSectionsStep := by
  intro hHyp _ hDegreeBound30 hBase hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := hBase k F S h n
  have hfin : {P : Place5 k F | P.order3 y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, Place5.valuation_order_zero]
    · exact hHyp k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have hTMem : ∀ P, P ∈ T ↔ P.order3 y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.order3 y).toNat with hN
  obtain ⟨u, huVal, huSupport, huSpec⟩ := exists_approximating_function hDegreeBound30 hI hM hC Q S T hQ
    (fun hNotMemT => ((hTMem Q).mp hNotMemT).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((hTMem P).mp hP).2.1) N
    (fun P => (-P.order3 y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P hPNotS hPQ => ?_⟩
  · have hValLeN : n P - P.order3 y ≤ N := by
      have h1 : (n P - P.order3 y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.order3 y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.order3 y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.bounded_mono232 (by omega) (P.bounded_mul67 hM (orderAtLeast_self P y) (huVal P hP)))
  · by_cases hLt25 : P.order3 y < 0
    · have hPInT : P ∈ T := (hTMem P).mpr ⟨hLt25.ne, hPNotS, hPQ⟩
      have hc : ((-P.order3 y).toNat : ℤ) = -P.order3 y := Int.toNat_of_nonneg (by omega)
      have := P.bounded_mul67 hM (orderAtLeast_self P y) (huSupport P hPInT)
      exact P.bounded_mono232 (by simp only [hc]; omega) this
    · have := P.bounded_mul67 hM (Or.inr (not_lt.mp hLt25) : P.OrderAtLeast3 0 y) (huSpec P hPQ)
      simpa using this

end ArithmeticCore.ValuedFunctionFields
