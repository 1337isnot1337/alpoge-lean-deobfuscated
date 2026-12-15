/- Reading edition
Builds a bounded plane presentation from a coprime Newton-polygon equation over the
rational function field. It finds a single place where x and y have poles of orders a and
b and are regular elsewhere.
-/

import P.Arithmetic.N.NewtonRegionPoleOrders

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlanePresentation

open ArithmeticCore.ValuedFunctionFields ArithmeticCore.ValuedFunctionFields.curve2 Polynomial Module

section PrimeUnder

variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]

theorem ratFunc_X_order_nonneg (h : FunctionFieldInputs) (Q Pinf : Place5 k (RatFunc k))
    (huniq : ∀ Q : Place5 k (RatFunc k), Q.order3 RatFunc.X = -1 → Q = Pinf) (hQ : Q ≠ Pinf) :
    0 ≤ Q.order3 RatFunc.X := by
  have : IsCurveFunctionField k (RatFunc k) := (h.regFull k).1
  rcases (h.regBase k).1 Q with ⟨c, hc⟩ | hX
  · have hOrderX : Q.OrderAtLeast3 0 (RatFunc.X - algebraMap k (RatFunc k) c + algebraMap k (RatFunc k) c) :=
      h.dualSpan k _ Q 0 _ _ (Or.inr (by rw [hc]; omega)) (Q.ordGe_zero_algebraMap h.valZero c)
    rw [sub_add_cancel] at hOrderX
    exact (Q.upperTail_iff_of_ne_zero RatFunc.X_ne_zero).mp hOrderX
  · exact absurd (huniq Q hX) hQ

variable {F : Type} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [IsCurveFunctionField k F]
  {a b : ℕ} {c : ℕ × ℕ → k}

theorem exists_unique_common_pole_with_orders (h : FunctionFieldInputs) (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hc : c (b, 0) ≠ 0) (hle : finrank (RatFunc k) F ≤ a) {y : F}
    (heq : y ^ a + ∑ p ∈ le_ack_five_factorial_add a b,
      algebraMap k F (c p) * algebraMap (RatFunc k) F RatFunc.X ^ p.1 * y ^ p.2 = 0) :
    ∃ P : Place5 k F, P.order3 (algebraMap (RatFunc k) F RatFunc.X) = -a ∧ P.order3 y = -b ∧
      ∀ Q : Place5 k F, Q ≠ P →
        Q.OrderAtLeast3 0 (algebraMap (RatFunc k) F RatFunc.X) ∧ Q.OrderAtLeast3 0 y := by
  classical
  have : IsCurveFunctionField k (RatFunc k) := (h.regFull k).1
  set x := algebraMap (RatFunc k) F RatFunc.X with hxDef
  have hx : x ≠ 0 := (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  obtain ⟨Pinf, hPinfMem, huniq⟩ := (h.regBase k).2.2
  obtain ⟨S, hS, hsum⟩ := h.regularExt k (RatFunc k) F Pinf
  have hOrderFormula : ∀ Q : Place5 k F,
      Q.order3 x = (Q.ramificationIndex (RatFunc k) : ℤ) * (Q.le_ack_five_factorial_add (RatFunc k)).order3 RatFunc.X :=
    fun Q => h.regular6 k _ F Q _ RatFunc.X_ne_zero
  have hpos : 0 < finrank (RatFunc k) F := Module.finrank_pos
  obtain ⟨P, hPMem, hPPos⟩ : ∃ P ∈ S, 0 < P.ramificationIndex (RatFunc k) := by
    by_contra hno
    have : ∑ Q ∈ S, Q.ramificationIndex (RatFunc k) = 0 :=
      Finset.sum_eq_zero fun Q hQ => Nat.eq_zero_of_not_pos fun hp => hno ⟨Q, hQ, hp⟩
    omega
  set e := P.ramificationIndex (RatFunc k) with heDef2
  have hPx : P.order3 x = -(e : ℤ) := by
    rw [hOrderFormula, (hS P).2 hPMem, hPinfMem]
    ring
  have hrel := pole_orders_ratio h ha hb hab hc hx heq P (by omega)
  rw [hPx] at hrel
  have hdvd : a ∣ e := by
    have : (a : ℤ) ∣ ((b * e : ℕ) : ℤ) := ⟨-P.order3 y, by push_cast; linarith⟩
    exact hab.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp this)
  have hELeFinrank : e ≤ finrank (RatFunc k) F :=
    hsum ▸ Finset.single_le_sum (f := fun Q : Place5 k F => Q.ramificationIndex (RatFunc k))
      (fun _ _ => Nat.zero_le _) hPMem
  have he : e = a := le_antisymm (hELeFinrank.trans hle) (Nat.le_of_dvd hPPos hdvd)
  refine ⟨P, by rw [hPx, he], ?_, fun Q hQ => ?_⟩
  · rw [he] at hrel
    have ha' : (0 : ℤ) < a := by exact_mod_cast ha
    nlinarith
  · have hxQ : 0 ≤ Q.order3 x := by
      rw [hOrderFormula]
      by_cases hPlaceInf : Q.le_ack_five_factorial_add (RatFunc k) = Pinf
      · have hQProp := (hS Q).1 hPlaceInf
        have hDegLe : e + Q.ramificationIndex (RatFunc k) ≤ finrank (RatFunc k) F := by
          rw [← hsum, heDef2, ← Finset.sum_pair (Ne.symm hQ)]
          refine Finset.sum_le_sum_of_subset fun R hR => ?_
          rcases Finset.mem_insert.mp hR with rfl | hR
          · exact hPMem
          · rw [Finset.mem_singleton.mp hR]
            exact hQProp
        have : Q.ramificationIndex (RatFunc k) = 0 := by omega
        simp [this]
      · exact mul_nonneg (by positivity) (ratFunc_X_order_nonneg h _ Pinf huniq hPlaceInf)
    exact ⟨Or.inr hxQ, regular_of_x_regular h hx heq Q hxQ⟩

end PrimeUnder

section Generators

variable {k : Type} [Field k] {L : Type} [Field L] [Algebra (RatFunc k) L] [Algebra k L]
  [IsScalarTower k (RatFunc k) L]

theorem adjoin_X_gen_eq_top (y : L) :
    IntermediateField.adjoin k {algebraMap (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y})
      RatFunc.X, IntermediateField.AdjoinSimple.gen (RatFunc k) y} = ⊤ := by
  set F := IntermediateField.adjoin (RatFunc k) {y}
  set x := algebraMap (RatFunc k) F RatFunc.X
  set A := IntermediateField.adjoin k {x, IntermediateField.AdjoinSimple.gen (RatFunc k) y}
  have hxA : Algebra.adjoin k {x} ≤ A.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (IntermediateField.subset_adjoin k _ (by simp)))
  have hPolyMem : ∀ q : k[X], algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ∈ A := by
    intro q
    let φ : k[X] →ₐ[k] F :=
      (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
    have hφ : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = aeval x q := by
      calc algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) = φ (aeval X q) := by
            rw [aeval_X_left_apply]
            rfl
        _ = aeval (φ X) q := (aeval_algHom_apply φ X q).symm
        _ = aeval x q := by simp [φ, x, RatFunc.algebraMap_X]
    rw [hφ]
    exact hxA (aeval_mem_adjoin_singleton k x)
  have hK : ∀ f : RatFunc k, algebraMap (RatFunc k) F f ∈ A := by
    intro f
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact A.div_mem (hPolyMem _) (hPolyMem _)
  rw [eq_top_iff]
  rintro ⟨z, hz⟩ -
  induction hz using IntermediateField.adjoin_induction with
  | mem w hw =>
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact IntermediateField.subset_adjoin k _ (Or.inr rfl)
  | algebraMap f => exact hK f
  | add w₁ w₂ _ _ h₁ h₂ => exact A.add_mem h₁ h₂
  | inv w _ h₁ => exact A.inv_mem h₁
  | mul w₁ w₂ _ _ h₁ h₂ => exact A.mul_mem h₁ h₂

end Generators

end ArithmeticCore.ValuedFunctionFields.curve2.PlanePresentation

namespace ArithmeticCore.ValuedFunctionFields.curve2

open ArithmeticCore.ValuedFunctionFields PlanePresentation Polynomial Module

theorem plane_presentation_exists : PlaneModelExistenceReduction := by
  intro h k _ _ _ a b c ha hb hab hc
  have : IsCurveFunctionField k (RatFunc k) := (h.regFull k).1
  set p : (RatFunc k)[X] := X ^ a + ∑ q ∈ le_ack_five_factorial_add a b,
    C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * X ^ q.2 with hp
  have hDegEq : (∑ q ∈ le_ack_five_factorial_add a b,
      C (algebraMap k (RatFunc k) (c q) * RatFunc.X ^ q.1) * (X : (RatFunc k)[X]) ^ q.2).degree
        < (a : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro q hq
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _)
      (by exact_mod_cast (mem_newtonRegion_iff.mp hq).1.2)
  have hpdeg : p.degree = a := by
    rw [hp, degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  have hp0 : p ≠ 0 := by
    intro h0
    rw [h0, degree_zero] at hpdeg
    exact WithBot.bot_ne_coe hpdeg
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure (RatFunc k)) p
    (by rw [hpdeg]; exact_mod_cast (by omega : a ≠ 0))
  have hint : IsIntegral (RatFunc k) y := Algebra.IsIntegral.isIntegral y
  have : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have : IsCurveFunctionField k (IntermediateField.adjoin (RatFunc k) {y}) :=
    h.auxA k (RatFunc k) _
  set y' := IntermediateField.AdjoinSimple.gen (RatFunc k) y
  have hpy : aeval y' p = 0 := by
    apply (algebraMap (IntermediateField.adjoin (RatFunc k) {y})
      (AlgebraicClosure (RatFunc k))).injective
    rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen, hy, map_zero]
  have heq : y' ^ a + ∑ q ∈ le_ack_five_factorial_add a b, algebraMap k _ (c q) *
      algebraMap (RatFunc k) _ RatFunc.X ^ q.1 * y' ^ q.2 = 0 := by
    rw [← hpy, hp]
    simp [map_sum, IsScalarTower.algebraMap_apply k (RatFunc k)
      (IntermediateField.adjoin (RatFunc k) {y})]
  have hle : finrank (RatFunc k) (IntermediateField.adjoin (RatFunc k) {y}) ≤ a := by
    rw [IntermediateField.adjoin.finrank hint]
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero _ y hp0 hy).trans hpdeg.le)
  obtain ⟨P, hPx, hPDeg, hreg⟩ := exists_unique_common_pole_with_orders h (by omega) (by omega) hab hc hle heq
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, y', P,
    ⟨by rw [aeval_planeCurvePoly]; exact heq, adjoin_X_gen_eq_top y, ⟨hPx, hPDeg⟩, hreg⟩⟩

end ArithmeticCore.ValuedFunctionFields.curve2
