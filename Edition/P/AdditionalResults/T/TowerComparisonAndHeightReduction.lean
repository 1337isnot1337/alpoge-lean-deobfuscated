/- Reading edition
Compares nested tower bounds with the master growth function and reduces valuations of
bounded algebraic quantities to normalized ratios whose valuation equals one at every
relevant place.
-/

import P.AdditionalResults.R.RatioHeightBoundAssembly
import P.AdditionalResults.A.AffineWeightedSystemHeightBounds

set_option autoImplicit false
namespace ValuationHeights3.IntegralityBounds
open MvPolynomial BoundContext ArithmeticBackground Matrix DerivationHeights SupplementaryConsequences SupplementaryConsequences.C.Construction16 ArithmeticCore.V.Vojta NumberField Sum
open Fintype (card)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree

theorem coeff_weight_le (g : ℕ) : T 170 (T (50 * T 8 g) (T 8 g)) ≤ W g := (T_comp_le le_rfl).trans ((T_le_tower_one _ _).trans (slotDegree_mono2 (by
  have a := succ_sq_le_twice_width_mul (large_T 8 g)
  have b := Nat.mul_le_mul_right (T 8 g) (show 65536 ≤ T 8 g from large_T 8 g)
  have c : 65536 ≤ T 8 g := large_T 8 g
  exact le_trans (by omega) (a.trans_eq (slotDegree_succ 8 _).symm)) 1))
theorem exists_jacobian_ratio_unit_valuation (al : AlgebraicDependenceBound4) (valuation5 : NullstellensatzBound) (lo : LocalLogApproximationAndSeparation) {L κ Λ I : Type} [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype I] {n g : ℕ}
    {D} {w : κ → L} {S : Fin (n + 1) → κ} (lam : Λ → ℚ) (a : I → L) (c : DualTranscendenceBasis ℚ D (w ∘ S)) (h : B.StructuralData g (w ∘ S) w) (k : card I ≤ g + g)
    (t : ∀ i, HasBoundedAlgebraicRelation4 ℚ (T 8 g) (w ∘ S) (a i)) : ∃ (U Λ' : Type) (_ : Fintype U) (_ : Fintype Λ') (mu : Λ' → ℚ)
      (u : Option U → Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ ⊕ Λ') ℤ) (j : Option U → L),
      card (Option U) + card Λ' ≤ T 6 (T (50 * T 8 g) (T 8 g)) ∧ (∀ β i, Bounded2 (T 6 (T (50 * T 8 g) (T 8 g))) (u β i)) ∧
      (∀ i, u none i = X (inl i)) ∧ (∀ β, j β ≠ 0 ∧ j β = ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L))
        (of fun a i => pderiv (inl a) (u β i)).det / ev (w ∘ S) (fun l => ((Sum.elim lam mu l : ℚ) : L)) (∏ i, u β i)) ∧
      ∀ (γ : I) (e l : ℕ) (s : Fin l → I), 0 < e → a γ ≠ 0 → weightedSimplex D (a γ) e (maxValuation2 · fun k => a (s k)) → ∃ k₀, ∀ O, Over ℚ O →
        (∀ β k, j β ^ e * a (s k) / a γ ^ e ∈ O) → O.valuation (j none ^ e * a (s k₀) / a γ ^ e) = 1 ∧ ∀ i, O.valuation (w (S i)) = 1 := by
  classical
  have n1 : n + 1 ≤ g := (Fintype.card_fin _).ge.trans (le_of_add_le_left h.2.1)
  have hWNonzero : ∀ i, w (S i) ≠ 0 := fun i => h.1.ne_zero i
  have a0 : ∀ j, Le j (T 0 g) g := fun j => Le.pairSub (self_le_T 0 g)
  have hFourGLe : g + g + (g + g) ≤ T 8 g := boostedConfig 2 0 (((a0 0).add (a0 0)).add ((a0 0).add (a0 0)))
  have ty : ∀ i, HasBoundedAlgebraicRelation4 ℚ (T 8 g) (w ∘ S) (w (S i)) := fun i => by
    simpa only [ev_X_inl, map_one, div_one] using gramBound_of_ratio al h (by omega) lam (bounded_mono184 (by omega) (bounded_X8 (inl (S i)))) (bounded_mono184 g.zero_le bounded_one6) (by simp)
  obtain ⟨U, u1, hU1, hUBound⟩ := lo ℚ L n D _ c (T 8 g) (Finset.univ.image (Sum.elim a (w ∘ S))) ⟨h.1, by
    have := Finset.card_image_le (s := Finset.univ) (f := Sum.elim a (w ∘ S))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this
    rw [Fintype.card_fin, Fintype.card_coe]; omega, fun b => by
      obtain ⟨_ | _, -, e⟩ := Finset.mem_image.1 b.2
      exacts [(congrArg (HasBoundedAlgebraicRelation4 ℚ _ _) e).mp (t _), (congrArg (HasBoundedAlgebraicRelation4 ℚ _ _) e).mp (ty _)]⟩
  have hGLeT : g ≤ T (50 * T 8 g) (T 8 g) := (self_le_T 8 g).trans (self_le_T _ _)
  generalize T (50 * T 8 g) (T 8 g) = d at u1 hU1 hGLeT ⊢
  choose m hm using fun (u : U) i => exists_adapted_valuation_subring ((hU1 u u.2).2 i) (w ∘ S)
  have d0 : ∀ j, Le j (T 0 d) (d + 1) := fun j => Le.pairSub ((Nat.add_le_add_left (show 1 ≤ 65536 by norm_num) d).trans (exponent_le_slotDegree 0 _))
  have d1 : ∀ j, Le j (T 0 d) (n + 1) := fun j => (d0 j).of_le2 (by omega)
  have d2 : ∀ j, Le j (T 0 d) (U.card + 1) := fun j => (d0 j).of_le2 (by omega)
  have hInvProd : logJacobianDet2 D (w ∘ S) = (∏ i, w (S i))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← det_diagonal]
    exact congrArg det (Matrix.ext fun a i => by rw [of_apply, c.dual, diagonal_apply]; split_ifs with e <;> simp [e])
  have hEvalLam : ∀ {Λ : Type} (lam : Λ → ℚ) (u : Fin (n + 1) → MvPolynomial (Fin (n + 1) ⊕ Λ) ℤ) v,
      (∀ i, ev (w ∘ S) (fun l => (lam l : L)) (u i) = v i) → logJacobianDet2 D v = ev (w ∘ S) (fun l => (lam l : L))
        (of fun a i => pderiv (inl a) (u i)).det / ev (w ∘ S) (fun l => (lam l : L)) (∏ i, u i) := fun lam u v e => by
    rw [← det_map_div_eq2, ← _root_.funext e]
    exact congrArg det (Matrix.ext fun a i => congrArg (· / _) (derivation_aeval_sum_elim_eq_pderiv (D a) (c.dual a) lam _))
  refine ⟨U, U × Fin (n + 1) × (Fin (n + 1) → Fin (d + 1)), inferInstance, inferInstance, fun i => m i.1 i.2.1 i.2.2,
    fun β i => β.elim (X (inl i)) fun u => equalityExponent (fun μ => X (inr (inr (u, i, μ)))) fun l => X (inl l),
    fun β => β.elim (logJacobianDet2 D (w ∘ S)) fun u => logJacobianDet2 D fun i => aeval (w ∘ S) (u.1 i), ?_, ?_, fun _ => rfl, ?_, fun γ e l s e0 z r => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ]
    exact boostedConfig 5 0 ((d2 _).add (((d2 _).of_le2 (Nat.le_succ _)).mul ((d1 _).mul ((d0 0).pow (d1 0)))))
  · rintro (_ | u) i <;> simp only [Option.elim, equalityExponent]
    · exact bounded_mono184 (le_trans (by norm_num) (large_T 6 d)) (bounded_X8 _)
    refine bounded_mono184 ?_ (bounded_sum_and_prod2 fun μ => bounded_mul50 (bounded_X8 _) (bounded_sum_and_prod2 fun l => bounded_mono184 ((mul_one _).trans_le (μ l).2.le) (bounded_pow3 (bounded_X8 _) _)).2).1
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    exact boostedConfig 3 0 ((Le.add Le.discriminant_estimates_le_bound ((d1 0).mul (d0 0))).add ((d0 0).pow (d1 0)))
  · rintro (_ | u) <;> simp only [Option.elim]
    · exact ⟨hInvProd.trans_ne (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hWNonzero i)), hEvalLam _ _ _ (ev_X_inl _ _)⟩
    exact ⟨(hU1 u u.2).1, hEvalLam _ _ _ fun i => (map_monomial_sum_eval _ _ _).trans (by simp only [ev_X_inl, ev_X_inr]; exact hm u i)⟩
  have un : ∀ O, Over ℚ O → (∀ (u : U) k, (logJacobianDet2 D fun i => aeval (w ∘ S) (u.1 i)) ^ e * a (s k) / a γ ^ e ∈ O) →
      ∀ i, Sum.elim a (w ∘ S) i ≠ 0 → O.valuation (Sum.elim a (w ∘ S) i) = 1 := fun O o p i q => by_contra fun v => by
    have f := fun i => Finset.mem_image_of_mem (Sum.elim a (w ∘ S)) (Finset.mem_univ i)
    obtain ⟨u, b, x⟩ := hUBound O o ⟨_, f i, q, v⟩
    have J := pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 (hU1 u b).1)) e
    refine (x _ (f (inl γ)) e l _ e0 (fun k => f (inl (s k))) r).not_ge ((le_div_iff₀' J).1 (Finset.sup_le fun k _ =>
      (le_div_iff₀' J).2 ?_))
    have := (O.valuation_le_one_iff _).2 (p ⟨u, b⟩ k)
    rwa [map_div₀, map_mul, map_pow, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 z)) e)] at this
  obtain ⟨k₀, hk0Ne⟩ : ∃ k, a (s k) ≠ 0 := by_contra fun q => by
    obtain ⟨Q, -, p⟩ := valuation5 ℚ L _ _ (T 8 g) _ (w ∘ S) ⟨h.1, by rw [Fintype.card_fin]; omega, ty⟩ {0} fun O o _ =>
      ⟨0, Finset.mem_singleton_self _, un O o (fun u k => by
        rw [not_not.1 (not_exists.1 q k), mul_zero, zero_div]; exact zero_mem _) (inr 0) (hWNonzero 0)⟩
    simpa using congrArg constantCoeff (h.1 (show aeval (w ∘ S) (X 0 * Q 0) = aeval (w ∘ S) (1 : MvPolynomial _ ℚ) by simpa using p))
  refine ⟨k₀, fun O o p => ?_⟩
  have v := un O o fun u => p (some u)
  have y : ∀ i, O.valuation (w (S i)) = 1 := fun i => v (inr i) (hWNonzero i)
  exact ⟨by simp [hInvProd, map_prod, y, show O.valuation (a γ) = 1 from v (inl γ) z, show O.valuation (a (s k₀)) = 1 from v (inl _) hk0Ne], y⟩

end
end ValuationHeights3.IntegralityBounds
