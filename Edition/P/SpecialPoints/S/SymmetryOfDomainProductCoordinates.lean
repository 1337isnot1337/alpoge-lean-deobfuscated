/- Reading edition
Shows that exchanging the two factors preserves the assembled coordinate vector and the
domain product condition, then applies an induction under environmental hypotheses.
-/

import P.PureShimura.P.ProductDatumSubspaceDecomposition
import P.SpecialPoints.F.FinitePowersOfPeriodDomains
import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.U
open PureShimura2 PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace PureShimura2.BoundedEquationFamily Matrix

theorem assemble_sum_swap {n n' m : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin m) {α : Type} (x : Fin n → α) (y : Fin n' → α) :
    hJT ((Equiv.sumComm _ _).trans e) y x = hJT e x y :=
  vec_ext_of_parts e (fun a => (concat_apply_equiv y x (.inr a)).trans (concat_apply_equiv x y (.inl a)).symm) fun a => (concat_apply_equiv y x (.inl a)).trans (concat_apply_equiv x y (.inr a)).symm
theorem domain_product_swap {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) : IsProductDatum ((Equiv.sumComm _ _).trans e) :=
  ⟨fun R _ y x => ext_iff_mulVec.2 fun z => by
    obtain ⟨b, a, rfl⟩ := exists_concat_eq ((Equiv.sumComm _ _).trans e) z
    rw [baseChangePointMap_eq, shifted_product_eq_block_diag, block_diag_mulVec_concat, assemble_sum_swap, assemble_sum_swap, assemble_sum_swap, ad_concat_mulVec h], fun y x => by rw [baseChangePointMap_eq, assemble_sum_swap, concat_mem_domain_iff h, and_comm],
    (base_point_concat h).trans (assemble_sum_swap e _ _).symm⟩
theorem low (v : Environment) : DuplicationModelHeightLowerBound := fun D E j e C h V p k w m l => by
  have a' := orbitClosureModel_principal v (C.base 3 three_pos dvd_rfl).1
  induction j generalizing E with
  | zero => exact fun _ => (Nat.zero_mul k).trans_le (Nat.zero_le _)
  | succ j ih =>
    intro t
    obtain ⟨E₀, e₀, h₀⟩ := PeriodDomainPowers.scale2 D j
    have s := domain_product_swap (h₀.levelPowerOperator_prod.2 h)
    have b := grading_rep v (admissible_of_index v.lv ((v.finiteIndex E).1 3 three_pos))
    have c : ∀ q : Fin (j + 1) → Vec2 D.n ℝ, shiftedVertexProduct e q = hJT ((Equiv.sumComm _ _).trans ((PeriodDomainPowers.degreeBlock e₀).trans e)) (shiftedVertexProduct e₀ (Fin.tail q)) (q 0) :=
      fun q => (PeriodDomainPowers.flatten_eq_append_head_tail e₀ e q).trans (assemble_sum_swap _ _ _).symm
    have z := (h.2.1 p).2 fun i => Siegel4.FiniteIndexZilberPink.subset_of_closed3 w.1 (m i)
    simp only [c] at t z ⊢
    have f := L.admissible_minimal_subspace z
    obtain ⟨G, g1, g2, hGConclusion⟩ := change_support_weight_bound s v (principal_congruence_product s v) a' b (heightLeftTail_of f) w
      (fun y u => t (Fin.cons y (Fin.tail p)) (Fin.cases u fun i => m i.succ)) (m 0)
    have hSdEq : E.sd _ = _ := (b.hFiberDim _ _ (L.compatible_of_admissible f)).2.symm.trans ((congrArg _ g2).trans ((b.hFiberDim _ _ (L.compatible_of_admissible g1)).2.trans (periodDim_pair_eq s g1)))
    have hSdLe : E₀.sd _ ≤ _ := periodDim_mono (minimal_le_of_admissible (admissible_projection s g1))
    have hInductiveBound := l _ _ (torsionCompat_fiber s g1).1 hGConclusion
    obtain ⟨x1, hZSecondCond⟩ := (concat_mem_domain_iff s _ _).1 z
    have hPartnerLeMappedProd := minimal_le_of_admissible (U := ((E₀.partner (shiftedVertexProduct e₀ (Fin.tail p))).prod ⊤).map (concatLinear ℚ _)) ⟨z, by
      rintro _ ⟨a, u, rfl⟩ _ ⟨a', u', rfl⟩
      exact ⟨(_, _), ⟨(L.admissible_minimal_subspace x1).2.1 _ u.1 _ u'.1, trivial⟩, (ad_concat_mulVec s _ _ _ _).symm⟩,
      L.mem_real_span_iff_rho_add_central.2 fun φ => ⟨(_, _), ⟨L.mem_real_span_iff_rho_add_central.1 (L.admissible_minimal_subspace x1).2.2 φ, trivial⟩, (comp_pair φ).symm⟩⟩
    have hTailInduction := ih E₀ e₀ h₀ (Fin.tail p) (fun i => m i.succ) fun q u => by
      obtain ⟨γ, i, y, o, r⟩ := t (Fin.cons (p 0) q) (Fin.cases (m 0) u)
      obtain ⟨α, i', β, -, rfl⟩ := (principal_congruence_product s v γ).1 i
      obtain ⟨y, y', rfl⟩ := exists_concat_eq ((Equiv.sumComm _ _).trans ((PeriodDomainPowers.degreeBlock e₀).trans e)) y
      rw [action_pair_concat] at r
      exact ⟨α, i', y, ⟨((concat_mem_domain_iff s _ _).1 o.1).1, L.realSpan_le_realSpan_iff.2 (fun a u => (mem_projection_iff.1 u).elim fun _ u => (hPartnerLeMappedProd u).elim fun _ u =>
        ((concat_inj_iff _ _ _ _).1 u.2).1 ▸ u.1.1) (mem_reduce_projection_iff.2 ⟨_, (congrArg (· ∈ project2 _) (concat_sub _ _ _ _)).mp o.2⟩)⟩, ((concat_inj_iff _ _ _ _).1 r).1⟩
    exact (add_one_mul j k).trans_le ((add_le_add (hTailInduction.trans hSdLe) hInductiveBound).trans hSdEq.ge)

end PureShimuraBounds2.U
