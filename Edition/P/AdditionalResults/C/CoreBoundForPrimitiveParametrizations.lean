/- Reading edition
Proves the core double-root counting property holds for any sequence of primitive rational
parametrizations with degrees tending to infinity, assuming the stated valuation and
integrality hypotheses.
-/

import P.AdditionalResults.U.UltraproductGermsAndDehomogenization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.IntersectionCountBound
open MvPolynomial BoundContext ArithmeticBackground SupplementaryConditions.TraceForms
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem core_of_pairConsistencyIndicator_of_tendsto (hV : derivationHeightEstimate) (ratio_mem_adjoin : CurveParamFacts) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → ArithmeticCompatibleForms Qbar 1} {q : ℕ → ArithmeticCompatibleForms Qbar 2}
    (hp : ∀ n, pairConsistencyIndicator (m n) (ι n) (q n)) (hm : Tendsto m hyperfilterNat atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := exists_model_for_weighted_support
  obtain ⟨E, hE⟩ := σ.exists_restriction
  obtain ⟨φ, hφ⟩ := exists_germ_ringHom (algebraMap Qbar E)
  have n0 : ∀ a : Polynomial Qbar, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have hXProp : ∀ i, CoordDual (X i : ArithmeticCompatibleForms Q 2) := fun i => (CoordDual.of_homogeneous_ne_zero (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz ratio_mem_adjoin hp hm (F := F) h
  have hDegLe : ∀ n i, (dehomogenizeBinary2 (ι n i)).natDegree ≤ m n := fun n i => (natDegree_aeval_le_totalDegree _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => dehomogenizeBinary2 (ι n i)) = x
  simp only [show ∀ n i, dehomogenizeBinary2 (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N hDegLe ⊢
  have x0 : ∀ᶠ n in hyperfilterNat, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (hXProp i)).and (slice_X (K := Qbar) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial Qbar, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := exists_germ_vector w
  have ev : ∀ F : ArithmeticCompatibleForms Q 2, ∀ᶠ n in hyperfilterNat, ((germRep (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (composeLeft n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, slice_C (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, eventually_component_add p r, eventually_out_add (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, slice_mul p (X i), slice_X (K := Qbar) i, eventually_out_mul (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : ArithmeticCompatibleForms Qbar 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← aeval_smul_of_is_homogeneous h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // jacobianDeterminant (f β) ≠ 0} → Fin 2 → ArithmeticCompatibleForms Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, CoordDual (f' o i) := by rintro (_ | β) i; exacts [hXProp _, hf _ _]
  have hNoneEqOne : jacobianDeterminant (f' none) = 1 := by simp [f', jacobianDeterminant]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := exists_uniform_valuation_bound2 hV (k := Q) φ ξ
    (germ_eq_iff_eventually.2 (by
      filter_upwards [hξ, x0, eventually_out_one (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((eq_zero_iff_eventually.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (slice_isHomogeneous2 h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (CoordDual.of_homogeneous_ne_zero (jacobian_isHomogeneous (hf' o)) (by
      rcases o with _ | β
      exacts [hNoneEqOne ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → ArithmeticCompatibleForms Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (jacobianDeterminant (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [eventually_exists_place_extending E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (eventually_slice_totalDegree (𝓗 o)), eventually_all.2 fun o => (eventually_out_div (eval₂Hom φ ξ (jacobianDeterminant (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (jacobianDeterminant (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((slice_mul (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), slice_C (τ := Fin 3) (∏ l, t l),
    eventually_out_ne_zero (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (slice_C (τ := Fin 3) (t l)).and (eventually_out_ne_zero (t0 l)), eventually_all.2 (slice_X (K := Qbar) (τ := Fin 3)),
    slice_mul (X 1 : ArithmeticCompatibleForms Q 2) (X 2), slice_C (τ := Fin 3) (1 : Q), eventually_out_one (K := Qbar)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 hModLt4 hComposeInr hComposeInl a7 hComposeOne ground_dominates_nine_ack_iterates
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (composeLeft n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (composeLeft n (jacobianDeterminant (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (composeLeft n (f' o 0 * f' o 1)) * algebraMap Qbar σ.Q (germRep (∏ l, t l) n)) := fun o => by
    obtain ⟨hScaledNOneLe, hTagCapacity, hFirstIndexCard, hConstructionCost, -⟩ := a2 o
    rw [hConstructionCost, a3, map_mul (aeval _), aeval_C] at hFirstIndexCard
    rw [← hTagCapacity, ← hFirstIndexCard]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val hScaledNOneLe)
  have hxNe := fun i => n0 _ (x0 i)
  have hw0EqOne : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (hxNe 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have hValLe : σ.ultralimitFiltration c ≤ m n := by
    have h1 := σ.mul_height_le_of_valuation_bound2 (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show composeLeft n (𝓗 (.inl 0)) = X 0 from hComposeInl 0, aeval_X, hw0EqOne] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine valuation_aeval_le_maxValuation_pow hO (le_trans (by rw [hw0EqOne, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.height_smul_of_ne_zero2 _ (inv_ne_zero (hxNe 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (height_polynomial_values_le g1 _ (hDegLe n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : Qbar | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (composeLeft n (jacobianDeterminant (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (composeLeft n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have hConstruction := count2 hT g1 tr ⟨c, c1, hValLe⟩ x0 (hDegLe n) none hModLt4 (by
      have h := v2 none
      rw [hNoneEqOne, show composeLeft n (f' none 0 * f' none 1) = _ from a7, hComposeInl, hComposeInl, show composeLeft n (1 : ArithmeticCompatibleForms Q 2) = _ from hComposeOne,
        show germRep (1 : Q) n = 1 from ground_dominates_nine_ack_iterates, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (hxNe 1) (hxNe 0))
        (div_ne_zero (hxNe 2) (hxNe 0))) ((map_ne_zero _).2 hModLt4))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show composeLeft n (𝓗 (.inl i.succ)) = _ from hComposeInl _, aeval_X, hw])⟩
      · exact .inr ⟨_, (hComposeInr l).2, (v1 (.inr (.inl l))).trans (by
          rw [show composeLeft n (𝓗 (.inr (.inl l))) = _ from (hComposeInr l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap Qbar σ.Q)).2 hModLt4
      have hx0Ne := hxNe 0
      rw [hh n _ _ (slice_isHomogeneous2 (jacobian_isHomogeneous (hf' o)) n), hh n _ _ (slice_isHomogeneous2 ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (composeLeft n (jacobianDeterminant (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (germRep (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, eval_aeval_polynomial]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hDegLe n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, slice_zero2, map_zero])⟩, h2, h3⟩

end
end SupplementaryConditions.IntersectionCountBound
