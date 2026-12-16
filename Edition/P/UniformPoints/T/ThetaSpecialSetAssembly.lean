/- Reading edition
Combines component counting, box section comparison and fiber differential inputs to
establish the theta special set specification.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.D.DegreeBoundForPolynomialImages
import P.UniformPoints.S.ScaledLocalChartEquations
set_option autoImplicit false
namespace UniformPoints2.ScaledLocalCharts.S
open MvPolynomial Set

theorem scaled_chart_comparison_of_component_bounds (component_count_of_linear_descent : UniformPoints2.S.componentCountBound) (degree_bound_of_iso_input : UniformPoints2.S.minimalRelationDegreeBound) (box_section_comparison_of_inputs : UniformPoints2.S.boundedRationalTranscendenceBasis) (fiber_bound_of_compatible_tensor_coordinates : UniformPoints2.S.generalTypeFiberUnique) : UniformPoints2.S.GeneralTypeSubfieldCount := by
  intro va k _ _ _ L _ _ N δ X ξ cut gaussVal top
  classical
  have hStep := box_section_comparison_of_inputs va k L N δ X ξ cut gaussVal top
  have c1 : N + 8 ≤ (δ + 2) ^ 2 ^ (N + 16) := le_trans (by omega) (((N + 16).lt_two_pow_self.trans (2 ^ (N + 16)).lt_two_pow_self).le.trans (Nat.pow_le_pow_left le_add_self _))
  have c2 : δ ≤ (δ + 2) ^ 2 ^ (N + 16) := le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos _).ne' _)
  rw [show 2 * N + 24 = N + 16 + (N + 8) by omega, pow_add 2 (N + 16), pow_mul]
  dsimp only at hStep
  generalize (δ + 2) ^ 2 ^ (N + 16) = c at hStep c1 c2
  obtain ⟨D, hD⟩ : ∃ D, D = (N + 1) * (c + 2) ^ N := ⟨_, rfl⟩
  obtain ⟨V, v1, v2⟩ := box (Fin N) c
  choose U u1 hTransBound using fun d => box (Option (Fin d)) D
  have sp : ∀ {ι : Type} [Fintype ι] {a : MvPolynomial ι k} {n : ℕ}, a.totalDegree ≤ n → ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun h γ m =>
    (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)
  choose T t1 t2 using fun i : Fin (N + 1) × Fin (D + 1) => exists_equations_for_ratio_vanishing (k := k) ((U i.1).filter (· none ≤ i.2)) (fun l : V => l.1.prod fun i e => ξ i ^ e)
    fun γ m => (u1 _ γ).1 (Finset.mem_filter.1 m).1
  choose 𝒵 hCardBound24 hDegreeEq16 hSpanMem19 using fun i => component_count_of_linear_descent k _ _ (T i) (t1 i)
  refine (encard_le_of_subsingleton_cover _ 𝒵 _ (B := (2 * (D + 1) + 4) ^ ((N + 2) * (c + N) ^ N + (D + (N + 1)) ^ (N + 1))) (fun i => (hCardBound24 i).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.succ_pos _) ?_))) (fun i Z z => fiber_bound_of_compatible_tensor_coordinates k L _ V (Fin i.1) (fun l => l.1.prod fun i e => ξ i ^ e)
    (fun o l => .inl (o, l)) (gen k _ _) Z (top ▸ IntermediateField.fg_adjoin_of_finite (finite_range ξ) : (⊤ : IntermediateField k L).FG) (hSpanMem19 i Z z)
      fun p m b => (t2 i p b).1 ((hDegreeEq16 i).le ⟨Z, z, m⟩)) fun W g => ?_).trans (Nat.cast_le.2 (le_of_eq_of_le (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]) (chart_count_le_tower_bound c1 hD)))
  · have := i.1.2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe] at hTransBound v2 ⊢
    exact add_le_add (Nat.mul_le_mul (by omega) (v2.trans_le (Nat.choose_le_pow _ _))) ((Finset.card_filter_le _ _).trans ((hTransBound _).trans_le ((Nat.choose_le_pow _ _).trans
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))))))
  obtain ⟨d, hDegBound, w, tb, hNormal, hw⟩ := hStep W g ⟨W.val⟩
  obtain ⟨a, b, a1, hScaleBound, hBBound, e⟩ := hw W.val
  obtain ⟨f1, f2, hIdentity⟩ := basis_generator_properties_under_inclusion tb hNormal
  rw [show W.val ∘ w = _ from funext e] at f1 f2 hIdentity
  obtain ⟨R, r1, r2, hRel⟩ := degree_bound_of_iso_input k L N δ X ξ cut gaussVal top c c2 _ a b a1 hScaleBound f1 f2
  rw [← hD] at hRel
  have hDegLe : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [hScaleBound, a1 o]
  let i : Fin (N + 1) × Fin (D + 1) := (⟨d, Nat.lt_succ_of_le hDegBound⟩, ⟨R.degreeOf none, Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans hRel)⟩)
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ (U d).filter (· none ≤ R.degreeOf none) → k,
      (∀ o, ∑ l : V, p (.inl (o, l)) • l.1.prod (fun i e => ξ i ^ e) = aeval ξ (o.elim b a)) ∧ map (eval p) (gen k _ _) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => sum_coeff_smul_eq_aeval V (R := o.elim b a) (fun γ m => (v1 γ).2 (sp (hDegLe o) γ m)) ξ,
      (map_eval_gen _ _).trans (rep _ fun γ m => Finset.mem_filter.2 ⟨(u1 _ γ).2 (sp hRel γ m), monomial_le_degreeOf none m⟩)⟩
  have q : UniformPoints2.S.ratioOfLinearForms (fun l : V => l.1.prod fun i e => ξ i ^ e) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b :=
    funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  have n0 := (p1 none).trans_ne hBBound
  obtain ⟨Z, z, m⟩ := (hDegreeEq16 i).ge ((t2 i p n0).2 ((congrArg₂ (aeval · ·) q p2).trans (r1.ge (Ideal.mem_span_singleton_self R))))
  rw [← q] at f1 hIdentity r2
  exact ⟨i, Z, z, p, ⟨m, n0, p2.trans_ne fun o => f2 ((RingHom.injective_iff_ker_eq_bot _).2 (r1.trans (Ideal.span_singleton_eq_bot.2 o))), f1,
    (degreeOf_generic_family_le _ fun γ m => (Finset.mem_filter.1 m).2).trans r2.le, (congrArg (fun W : IntermediateField k L => GT.GeneralType2 k W) hIdentity).mpr g⟩, hIdentity⟩
end UniformPoints2.ScaledLocalCharts.S
