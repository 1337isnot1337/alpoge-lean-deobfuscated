/- Reading edition
Defines a set of paired theta coordinates under inequivalent group elements, proving it is
closed, stable under automorphisms fixing algebraic numbers, and locally cut out by
polynomial conditions.
-/

import P.PureShimura.P.ProjectiveThetaClosurePoints
import P.PureShimura.P.PoincareSeriesLocalApproximation

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Z.logT
open Matrix MvPolynomial Filter Topology PureShimura2.Datum2 PureShimura2.H PureShimura2.L PureShimura2.LinearGroup
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2 AlgNumbers)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.EntrywiseAnalyticAt (ProjectiveThetaImageInvariance)
variable {M : ℕ} {D : Datum2} (C : D.ThetaFamilyData) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem valuation_natCast_dvd (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem exists_maximizer (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, hbNe⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 hbNe)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def nonCongruentThetaPairs : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → IntGL D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.level2 M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = embed2 (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.level2 3 ∧ C.θ M (act2 (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = embed2 (C.θ M) c₀ (act2 (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (hCubeMul : 3 ∣ M)
include M0 hCubeMul
theorem exists_slot_diff_ne_zero {e} (h : e ∈ nonCongruentThetaPairs C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 hCubeMul).1.sep _ (action_mem_domain2 (a 0).1 m) _ (action_mem_domain2 (a 1).1 m)).1 (proportional_of_div_eq (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion canonical_heights_holds3 dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (roundedWeight_le_scaled hCubeMul b) (a 0).1)⟩ (by rw [EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ← e, arithmetic_action_inv_apply2]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem aut_preserves_pairSet (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ AlgNumbers, σ a = a) : ∀ e ∈ nonCongruentThetaPairs C c₁ T c₀, (fun j => σ (e j)) ∈ nonCongruentThetaPairs C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 hCubeMul (h _ (rootOfUnity_mem_algebraic C M0 hCubeMul))
  obtain ⟨x', u, k1_2, k2⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (rootOfUnity_mem_algebraic C three_pos dvd_rfl))).2 _ _ _ k1_2 (C.wf _ _ _ _ k1_2).2.2.1
  have k : ∀ s, ∃ β ∈ D.level2 3, sameValueAt M (γ s).1 β.1 ∧ Siegel2.F.GaloisRelated D.X (C.θ M) σ (act2 (γ s) x) (act2 β x') := fun s => by
    obtain ⟨z, v, l1, hzSpec⟩ := ex.1 _ (action_mem_domain2 (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (correspondenceOfDatum C).modularAction k1_2 (a s).1 l1
    have := sameValueAt_trans (sameValueAt_symm (sameValueAt_mul2 hzSpec congr_refl2)) (sameValueAt_trans (l M M0) (sameValueAt_mul2 congr_refl2 k2))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 hzSpec⟩
  choose β b1 b2 first_index_card_le_two_pow_T using k
  exact ⟨x', j.2.1, β, fun w => n ((mul_inv_mem_iff_congr (a 1).1 (a 0).1).2 (sameValueAt_trans (b2 1) (sameValueAt_trans ((mul_inv_mem_iff_congr (b1 1) (b1 0)).1 w)
    (sameValueAt_symm (b2 0))))), (theta_ne_zero_iff_of_translation j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (aut_projEmbed_eq j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨b1 s, (theta_ne_zero_iff_of_translation (first_index_card_le_two_pow_T s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (aut_projEmbed_eq (first_index_card_le_two_pow_T s) _ i)⟩⟩
theorem isClosed_pairSet (c : ThetaCoordinateChange D) (hT : T ∈ C.𝒯 3) : IsClosed (nonCongruentThetaPairs C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : Vec2 D.n ℝ × (Fin 2 → IntGL D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.level2 M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = embed2 (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.level2 3 ∧ C.θ M (act2 (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = embed2 (C.θ M) c₀ (act2 (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ nonCongruentThetaPairs C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, theta_mem_projective_cone, y2, hYProp8, hStab7, hgLast⟩ := exists_translates_converging_in_domain c (first_index_card_le_two_pow_T C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β b1 b2 using fun s => weightLevelSet M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, theta_mem_projective_cone, β, fun w => ?_, hStab7, hgLast.symm, e2, fun s => ⟨b1 s, (limit_theta_nonzero_and_eq c (C.base M M0 hCubeMul).1 (action_mem_domain2 (b1 s) theta_mem_projective_cone)
    (tendsto_arithmeticAction_within (b1 s) hYProp8) (x := fun e => act2 ((p e).2 s) (p e).1) ((hp.and (b2 s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((b2 0).and (b2 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := theta_proportional_under_congruence (C.base M M0 hCubeMul).1 a.2 (action_mem_domain2 (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, EntrywiseAnalyticAt.P.arithmeticAction_mul_apply] at this
theorem pairSet_locally_constructible (cn : ProjectiveThetaImageInvariance) (c : ThetaCoordinateChange D) : ∀ e ∈ nonCongruentThetaPairs C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, transport2 (nonCongruentThetaPairs C c₁ T c₀) z → eval z h ≠ 0 → z ∈ nonCongruentThetaPairs C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 hCubeMul).1
  obtain ⟨b, hb⟩ := exists_slot_diff_ne_zero M0 hCubeMul he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.ratIndicator _ (action_mem_domain2 (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = embed2 (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = embed2 (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, theta_mem_projective_cone, y2, hYProp8⟩ := eq_projEmbed_of_polyClosure B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, action_mem_domain2 (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, theta_mem_projective_cone, y2, hYProp8, (thetaThree_of_polyClosure cn c basisChange_one (fun γ g => ⟨γ, roundedWeight_le_scaled hCubeMul g, (one_mul _).trans (mul_one _).symm⟩) C M0 hCubeMul
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, action_mem_domain2 (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (modularAction_one2 _)).trans
          (proportional_normalized (theta_proportional_under_congruence (first_index_card_le_two_pow_T C) (a s).1 m))).symm⟩) theta_mem_projective_cone y2 hYProp8).trans (congrArg _ (modularAction_one2 y))⟩
  choose y theta_mem_projective_cone y2 hYProp8 hStab7 using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (hStab7 s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β b1 b2 using fun s => ((first_index_card_le_two_pow_T C).sep _ (theta_mem_projective_cone 0) _ (theta_mem_projective_cone s)).1 (proportional_of_div_eq (n 0) (n s) (congrFun ((hStab7 s).symm.trans (hStab7 0))))
  refine ⟨y 0, theta_mem_projective_cone 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, hStab7 0, e2, fun s =>
    ⟨b1 s, by rw [← b2]; exact ⟨y2 s, hYProp8 s⟩⟩⟩
  have := proportional_normalized (c₀ := c₀) (theta_proportional_under_congruence B w (action_mem_domain2 (b1 0) (theta_mem_projective_cone 0)))
  rw [← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, inv_mul_cancel_right, ← b2, ← b2, ← hYProp8, ← hYProp8] at this
  exact congrFun this b
omit M0 hCubeMul

theorem theta_congruence_up_to_sign (cn : ProjectiveThetaImageInvariance) (ch : FunctionalTranscendence.PeriodCoordinateTopology) (down2 : ThetaHeightBoundOfGeneratingSet) (hPolar : integralityProp) : thetaRigidity := by
  intro D C M M0 hCubeMul
  obtain ⟨c, -⟩ := ch D
  choose N hPos13 hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => hPolar _ _ (nonCongruentThetaPairs C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (aut_preserves_pairSet M0 hCubeMul) fun z hz => by
      simpa only [map_sub, aeval_X] using exists_slot_diff_ne_zero M0 hCubeMul ((down2 _).2 _ (isClosed_pairSet M0 hCubeMul c t.2.1.2) (pairSet_locally_constructible M0 hCubeMul cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => hPos13 t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, k1_2, k2⟩ := exists_maximizer O ((first_index_card_le_two_pow_T C).model.ne x m)
  obtain ⟨T, hT, hValGe⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, k2, k1_2, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (valuation_natCast_dvd O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (embed2 (C.θ 3) c₁ x))
      fun p => embed2 (C.θ M) c₀ (![x, act2 γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), k1_2, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le hValGe).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (EntrywiseAnalyticAt.P.arithmeticAction_one_apply x)).trans_ne n,
          congrArg (embed2 (C.θ M) c₀) (EntrywiseAnalyticAt.P.arithmeticAction_one_apply x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ hValGe))
      · exact k2 i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end PureShimura2.Z.logT
