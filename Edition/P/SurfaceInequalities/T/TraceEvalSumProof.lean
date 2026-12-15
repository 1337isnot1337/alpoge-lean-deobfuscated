/- Reading edition
Expresses the trace as the negated next coefficient of the multiplication characteristic
polynomial, then proves trace polynomial values at a point equal sums of function values
over places above it.
-/

import P.SurfaceInequalities.P.PlaceEvaluationOfPolynomials

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open Module ValuedFunctionFields IntermediateField Polynomial
open scoped Classical

namespace TraceEvalSum

theorem trace_eq_neg_charpoly_next_coeff {L K : Type} [Field L] [Field K] [Algebra L K] [FiniteDimensional L K]
    (φ : K) : Algebra.trace L K φ = -(LinearMap.mulLeft L φ).charpoly.nextCoeff := by
  rw [Algebra.trace_apply, LinearMap.trace_eq_matrix_trace L (Module.finBasis L K),
    Matrix.trace_eq_neg_charpoly_nextCoeff, LinearMap.charpoly_toMatrix]
  rfl

end TraceEvalSum

open TraceEvalSum in
theorem trace_eval_sum_proof : TraceEvalSumStep := by
  intro hC hO hT k K _ _ _ _ X s b hb φ hφ c hc
  obtain ⟨hx, hfin, -, -, hy⟩ := hO k K X s b hb
  have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (k := k) (F := K)
  have : CharZero k := IsCurveFunctionField.charZero3 (k := k) (F := K)
  have hAdjoinNe : k⟮X.x⟯ ≠ ⊥ := by
    intro h
    have hmem : X.x ∈ k⟮X.x⟯ := mem_adjoin_simple_self k X.x
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨a, ha⟩ := hmem
    exact hx (ha ▸ isAlgebraic_algebraMap a)
  obtain ⟨hFinite, -⟩ := hC.auxB2 k K k⟮X.x⟯ hAdjoinNe
  set L := k⟮X.x⟯ with hL
  set g : L := AdjoinSimple.gen k X.x with hgDef
  have hg : algebraMap L K g = X.x := AdjoinSimple.algebraMap_gen k X.x
  have hxc : ∀ a : k, X.x - algebraMap k K a ≠ 0 := fun a h =>
    hx (by rw [sub_eq_zero.mp h]; exact isAlgebraic_algebraMap a)
  have hMapEq : algebraMap L K (g - algebraMap k L c) = X.x - algebraMap k K c := by
    rw [map_sub, hg, ← IsScalarTower.algebraMap_apply]
  have hSubNe : g - algebraMap k L c ≠ 0 := by
    intro h
    apply hxc c
    rw [← hMapEq, h, map_zero]
  have : IsCurveFunctionField k (RatFunc k) := (hC.regFull k).1
  obtain ⟨-, hex, -⟩ := hC.regBase k
  let e := RatFunc.algEquivOfTranscendental X.x hx
  have heX : e RatFunc.X = g := by
    rw [← RatFunc.algEquivOfTranscendental_symm_gen X.x hx]
    exact e.apply_symm_apply _
  let ψ : SemilinearFieldIso k (RatFunc k) L := ⟨e.toRingEquiv, RingEquiv.refl k, fun a => e.commutes a⟩
  obtain ⟨P₀, hP₀, huniq⟩ := hex c
  set P : Place5 k L := P₀.mapPlace ψ with hPEq
  have hPc : P.order3 (g - algebraMap k L c) = 1 := by
    have h := (hC.inertiaBase k (RatFunc k) L ψ P₀ (RatFunc.X - algebraMap k (RatFunc k) c)).1
    have h' : ψ.σ (RatFunc.X - algebraMap k (RatFunc k) c) = g - algebraMap k L c := by
      show e (RatFunc.X - algebraMap k (RatFunc k) c) = _
      rw [map_sub, heX, AlgEquiv.commutes]
    rw [h', hP₀] at h
    exact h
  have hUniquePlace : ∀ P' : Place5 k L, P'.order3 (g - algebraMap k L c) = 1 → P' = P := by
    intro P' hP'
    have h := (hC.inertiaBase k L (RatFunc k) ψ.symm P' (g - algebraMap k L c)).1
    have h' : ψ.symm.σ (g - algebraMap k L c) = RatFunc.X - algebraMap k (RatFunc k) c := by
      show e.symm (g - algebraMap k L c) = _
      rw [map_sub, AlgEquiv.commutes, hgDef, RatFunc.algEquivOfTranscendental_symm_gen]
    rw [h', hP'] at h
    calc P' = (P'.mapPlace ψ.symm).mapPlace ψ := (Place5.transport_transport_symm ψ P').symm
      _ = P := by rw [huniq _ h]
  have hRamOne2 : ∀ Q : Place5 k K, Q.OrderAtLeast3 1 (X.x - algebraMap k K c) → Q.le_ack_five_factorial_add L = P ∧ Q.ramificationIndex L = 1 := by
    intro Q hQ
    obtain ⟨-, -, hK, hK0, -⟩ := (hy Q).2 c hQ
    have h1 : Q.order3 (X.x - algebraMap k K c) = 1 := by
      have := hK0 hc
      omega
    have h2 := hC.regular6 k L K Q _ hSubNe
    rw [hMapEq, h1] at h2
    have hr : ((Q.ramificationIndex L : ℕ) : ℤ) = 1 := Int.eq_one_of_mul_eq_one_right (by positivity) h2.symm
    have ho : (Q.le_ack_five_factorial_add L).order3 (g - algebraMap k L c) = 1 := by
      rw [hr, one_mul] at h2
      exact h2.symm
    exact ⟨hUniquePlace _ ho, by exact_mod_cast hr⟩
  have hPoleOf : ∀ Q : Place5 k K, Q.le_ack_five_factorial_add L = P → Q.OrderAtLeast3 1 (X.x - algebraMap k K c) := by
    intro Q hQ
    have h2 := hC.regular6 k L K Q _ hSubNe
    rw [hMapEq, hQ, hPc, mul_one] at h2
    refine Or.inr ?_
    rw [h2]
    rcases Nat.eq_zero_or_pos (Q.ramificationIndex L) with h0 | h0
    · exfalso
      rw [h0, Nat.cast_zero] at h2
      have hi : Q.OrderAtLeast3 0 (X.x - algebraMap k K c)⁻¹ := Q.inv_upperTail_zero hC (hxc c) h2
      have hInvMem : (X.x - algebraMap k K c)⁻¹ ∈ Q.R := (hC.hMemIff k K Q _).2 hi
      have hPR : (g - algebraMap k L c)⁻¹ ∈ P.R := by
        rw [← hQ]
        show (g - algebraMap k L c)⁻¹ ∈ Q.R.comap (algebraMap L K)
        rw [ValuationSubring.mem_comap, map_inv₀, hMapEq]
        exact hInvMem
      have hValInv := (hC.hMemIff k L P _).1 hPR
      rw [P.upperTail_iff_of_ne_zero (inv_ne_zero hSubNe), P.valuation_order_inv hC.existence3 hSubNe, hPc] at hValInv
      omega
    · exact_mod_cast h0
  have hreg : ∀ Q : Place5 k K, Q.le_ack_five_factorial_add L = P → Q.OrderAtLeast3 0 φ := fun Q hQ =>
    hφ Q ((hy Q).2 c (hPoleOf Q hQ)).1
  obtain ⟨S, hS, hSSpec, hCharpoly⟩ := hC.regularCover k L K P φ hreg
  obtain ⟨S', hS', hsum⟩ := hC.regularExt k L K P
  have hSEq : S' = S := Finset.ext fun Q => by rw [← hS', hS]
  have hRamOne : ∀ Q ∈ S, Q.ramificationIndex L = 1 := fun Q hQ => (hRamOne2 Q (hPoleOf Q ((hS Q).2 hQ))).2
  have hcard : S.card = finrank L K := by
    rw [← hsum, hSEq, Finset.card_eq_sum_ones]
    exact Finset.sum_congr rfl fun Q hQ => (hRamOne Q hQ).symm
  have hCharDeg : (LinearMap.mulLeft L φ).charpoly.natDegree = finrank L K :=
    LinearMap.charpoly_natDegree _
  have hpos : 0 < finrank L K := Module.finrank_pos
  have hProdEq : ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) ^ Q.ramificationIndex L = ∏ Q ∈ S, (Polynomial.X - C (Q.val φ)) :=
    Finset.prod_congr rfl fun Q hQ => by rw [hRamOne Q hQ, pow_one]
  rw [hProdEq, hCharDeg] at hCharpoly
  have hCoeffEq := congrArg (fun p => p.coeff (finrank L K - 1)) hCharpoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hCoeffEq
  have hlt : finrank L K - 1 < finrank L K + 1 := by omega
  simp only [Finset.sum_ite_eq, Finset.mem_range, hlt, ↓reduceIte] at hCoeffEq
  have hnd : (∏ Q ∈ S, (Polynomial.X - C (Q.val φ))).natDegree = finrank L K := by
    rw [natDegree_finsetProd_X_sub_C_eq_card, hcard]
  have hnc := prod_X_sub_C_nextCoeff (s := S) (fun Q => Q.val φ)
  rw [nextCoeff_of_natDegree_pos (by omega), hnd] at hnc
  have hNextCoeff := trace_eq_neg_charpoly_next_coeff (L := L) φ
  rw [nextCoeff_of_natDegree_pos (by omega), hCharDeg] at hNextCoeff
  have hIs : aeval g (translateWitt X φ) = Algebra.trace L K φ := (hT k K X φ hφ).1
  calc (translateWitt X φ).eval c = P.val (aeval g (translateWitt X φ)) := (val_aeval_eq_eval_of_order_ge_one hC P (Or.inr hPc.ge) _).symm
    _ = P.val (-(LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := by rw [hIs, hNextCoeff]
    _ = -P.val ((LinearMap.mulLeft L φ).charpoly.coeff (finrank L K - 1)) := P.val_neg2 hC (hSSpec _)
    _ = ∑ Q ∈ S, Q.val φ := by rw [hCoeffEq, hnc, neg_neg]
    _ = ∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val φ :=
      (finsum_cond_eq_sum_of_cond_iff _ fun {Q} _ =>
        ⟨fun h => (hS Q).1 (hRamOne2 Q h).1, fun h => hPoleOf Q ((hS Q).2 h)⟩).symm

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
