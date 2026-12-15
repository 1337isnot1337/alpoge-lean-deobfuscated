/- Reading edition
Combines definability results for bounded moments, frame coordinates and function families
to handle existential frame witnesses and assemble the curve model interface.
-/

import P.Vojta.B.BranchDataDefinableConsequences

noncomputable section

namespace ArithmeticCore.Vojta.BranchDataConsequences

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open scoped Classical

variable {Γ : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem few_optimal_weights {P : Type} [HasSize P] (n₀ n₁ : P → ℕ) : IsAdmissible8 fun π => auxiliaryWeights (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (ShiftChainCondition.const 5).of_le2 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_five⟩

variable (H : EffectiveFormInputs)
include H

theorem tower_submodules_exists_dual_moments {r N : Γ.P → ℕ} {f} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hr : ShiftChainCondition r) (hN : ShiftChainCondition N)
    (hf : uniformlyDefinableFunctions Γ C (fun π => Fin (r π)) f) : UniformlyDefinable Γ fun π x => ∃ J : Fin (r π) → ℕ × ℕ × ℕ,
      (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, weightedFiberMoment (X π x) (C π x).z (J j) (f π x i) = if i = j then 1 else 0 := by
  refine UniformlyDefinable.congr ?_ fun π x => exists_dual_indices_iff_bounded _ _ _ _ _
  refine H.defs.forallIndex (.fin hr) fun Γ₁ ρ₁ j => ?_
  have N₁ := hN.comp ρ₁.components2
  refine H.defs.existsIndex (.abelianProd (few_fin_succ N₁) (.abelianProd (few_fin_succ N₁) (few_fin_succ N₁))) fun Γ₂ ρ₂ t => ?_
  have N₂ := N₁.comp ρ₂.components2
  have P₂ := pull (pull P ρ₁) ρ₂
  have t₁ := fin_val_bounded N₂ fun π => (t π).1
  have t₂ := fin_val_bounded N₂ fun π => (t π).2.1
  have t₃ := fin_val_bounded N₂ fun π => (t π).2.2
  refine H.defs.and (H.defs.not (definable_value_mem_range H P₂ (H.liftData5.nat t₁)))
    (H.defs.forallIndex (.fin ((hr.comp ρ₁.components2).comp ρ₂.components2)) fun slot7 deltaAux i => ?_)
  exact H.liftData5.eq (profile_moment_definable H (pull P₂ deltaAux) (t₁.comp deltaAux.components2) (t₂.comp deltaAux.components2) (t₃.comp deltaAux.components2)
    (((hf.pull ρ₁).pull ρ₂).pullback4 deltaAux i)) (H.liftData5.nat ((ShiftChainCondition.const 1).of_le2 fun π => by split_ifs <;> simp))

theorem bounded_coordinate_chart {N : Γ.P → ℕ} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hN : ShiftChainCondition N) : UniformlyDefinable Γ fun π x =>
    ∃ (j : Fin 2) (l l' : ℕ), l ≤ N π ∧ l' ≤ N π ∧ (X π x).x = l' + ((C π x).z j - l)⁻¹ := by
  refine UniformlyDefinable.congr (R := fun π x => ∃ t : Fin 2 × Fin (N π + 1) × Fin (N π + 1),
    (X π x).x = (t.2.2 : ℕ) + ((C π x).z t.1 - (t.2.1 : ℕ))⁻¹) ?_ fun π x =>
      ⟨fun ⟨j, l, l', h, h', e⟩ => ⟨(j, ⟨l, Nat.lt_succ_of_le h⟩, ⟨l', Nat.lt_succ_of_le h'⟩), e⟩,
        fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.1.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩
  refine H.defs.existsIndex (.abelianProd (.const _) (.abelianProd (few_fin_succ hN) (few_fin_succ hN))) fun Γ' ρ t => ?_
  have c := P.cur.pull ρ
  have N' := hN.comp ρ.components2
  exact H.fn.eq c (P.x.pull ρ) (H.fn.add c (H.fn.nat c (fin_val_bounded N' fun π => (t π).2.2)) (H.fn.inv c
    (H.fn.sub c (H.fn.gen (fun π => (t π).1) c) (H.fn.nat c (fin_val_bounded N' fun π => (t π).2.1)))))

theorem tower_submodules_generic_fiber_dist_bound {g n₀ n₁ N : Γ.P → ℕ} {e : ∀ π x w, Fin (dim (g π) w) → (C π x).K} (P : Vojta.BasePointFreePencilTrick Γ C X s b)
    (hg : ShiftChainCondition g) (h₀ : ShiftChainCondition n₀) (h₁ : ShiftChainCondition n₁) (hN : ShiftChainCondition N)
    (he : uniformlyDefinableFunctions Γ C (fun π => PointedCurveExistence (g π) (n₀ π) (n₁ π)) fun π x j => e π x j.1 j.2) :
    UniformlyDefinable Γ fun π x => IsNormalizedFrameData (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z (X π x) (b π x) (e π x) := by
  have ne : UniformlyDefinable Γ fun π x => ∀ i, b π x i ≠ 0 :=
    H.defs.forallIndex (.fin P.card) fun _ ρ i => H.liftData5.ne (P.parameterCoords.pullback4 ρ i) H.liftData5.zero
  have bs : UniformlyDefinable Γ fun π x => ∀ w : auxiliaryWeights (n₀ π) (n₁ π), IsSectionBasis (X π x) w (e π x w) ∧
      ∃ J : Fin (dim (g π) w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N π, N π, N π) ∧ ((J j).1 : ℂ) ∉ Set.range (b π x)) ∧
        ∀ i j, weightedFiberMoment (X π x) (C π x).z (J j) (e π x w i) = if i = j then 1 else 0 := by
    refine H.defs.forallIndex (few_optimal_weights n₀ n₁) fun Γ' ρ w => ?_
    have hw : ShiftChainCondition fun π => ((w π).1 : ℕ) := (((((ShiftChainCondition.const 2).mul h₀).add h₁).add (.const 2)).comp ρ.components2).of_le2
      fun π => weight_le_of_mem (w π).2
    have hr : ShiftChainCondition fun π => dim (g (ρ.par π)) (w π) := ((ShiftChainCondition.const 2).mul hw).sub2.mul (hg.comp ρ.components2).sub2
    have hf : uniformlyDefinableFunctions Γ' (ρ.pullback5 C) (fun π => Fin (dim (g (ρ.par π)) (w π))) fun π x => e _ (ρ.pt x) (w π) :=
      uniformlyDefinableFunctions.intro fun Γ'' ρ' i => (he.pull ρ).pullback4 ρ' fun π => ⟨w _, i π⟩
    exact H.defs.and (tower_submodules_basis_condition H (pull P ρ) hw hr hf) (tower_submodules_exists_dual_moments H (pull P ρ) hr (hN.comp ρ.components2) hf)
  refine (H.defs.and (H.defs.pure fun π => 2 ≤ g π ∧ 2 ≤ n₀ π ∧ 2 ≤ n₁ π) (H.defs.and (H.pl.genus2 P.cur hg)
    (H.defs.and (bounded_coordinate_chart H P hN) (H.defs.and (tower_submodules_exists_small_cover H P) (H.defs.and ne (H.defs.and
      (vanishing_weights H (w := fun π => 2 * n₀ π + n₁ π + 1) P hN) bs)))))).congr fun π x => ?_
  exact ⟨fun h => ⟨h.low, h.genus2, h.x, h.branch, h.ne, h.vanishing_weights.1, fun w => h.basis w w.2⟩,
    fun ⟨a, a', c, d, d', f, f'⟩ => ⟨a, a', c, d, d', ⟨f, le_rfl⟩, fun w hw => f' ⟨w, hw⟩⟩⟩

theorem definable_exists_frame_family {g n₀ n₁ N : Γ.P → ℕ}
    {R : ∀ π x, Frame ℂ (C π x).K → (PointedCurveExistence (g π) (n₀ π) (n₁ π) → (C π x).K) → Prop} (hC : UniformlyFilteredDefinable Γ C) (hs : ShiftChainCondition s)
    (hb : IsDefinableFamily Γ (fun π => Fin (s π)) b) (hg : ShiftChainCondition g) (h₀ : ShiftChainCondition n₀) (h₁ : ShiftChainCondition n₁) (hN : ShiftChainCondition N)
    (hR : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.pullback5 C π x).K) (e : ∀ π x w, Fin (dim (g (ρ.par π)) w) → (ρ.pullback5 C π x).K),
      (definableFunctionFamily Γ' (ρ.pullback5 C) fun π x => (X π x).x) → (uniformlyDefinableFunctions Γ' (ρ.pullback5 C)
        (fun π => PointedCurveExistence (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π))) fun π x j => e π x j.1 j.2) →
      (∀ π x, IsNormalizedFrameData (g (ρ.par π)) (n₀ (ρ.par π)) (n₁ (ρ.par π)) (N (ρ.par π)) (N (ρ.par π)) (ρ.pullback5 C π x).z (X π x)
        (b _ (ρ.pt x)) (e π x)) → UniformlyDefinable Γ' fun π x => R _ (ρ.pt x) (X π x) fun j => e π x j.1 j.2) :
    UniformlyDefinable Γ fun π x => ∃ X e, IsNormalizedFrameData (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) e ∧
      R π x X fun j => e j.1 j.2 := by
  refine UniformlyDefinable.congr (R := fun π x => ∃ X, ∃ f : PointedCurveExistence (g π) (n₀ π) (n₁ π) → (C π x).K,
    IsNormalizedFrameData (g π) (n₀ π) (n₁ π) (N π) (N π) (C π x).z X (b π x) (extendByZeroAtWeight f) ∧ R π x X fun j => extendByZeroAtWeight f j.1 j.2) ?_
    fun π x => exists_congr fun X => ⟨fun ⟨e, h, r⟩ => ⟨_, distBound_fillSegment h, by simpa only [fillSegmentVertices_apply] using r⟩,
      fun ⟨f, h⟩ => ⟨_, h⟩⟩
  refine H.fn.shiftChain N hC hN (fun π x X h => ⟨X, ?_, h⟩) fun Γ₁ ρ₁ X hX => ?_
  · obtain ⟨f, h, -⟩ := h
    rw [degree_frame_x_eq_index_weight H.functionDegree]
    exact (Nat.le_add_right _ _).trans h.card
  have P₁ : Vojta.BasePointFreePencilTrick Γ₁ (ρ₁.pullback5 C) X (fun π => s (ρ₁.par π)) fun _ x => b _ (ρ₁.pt x) :=
    ⟨hC.pull ρ₁, hX, hs.comp ρ₁.components2, hb.pull ρ₁⟩
  have hFunProp : ShiftChainCondition fun π => (2 * n₀ π + n₁ π + 2) * (2 * g π + 2 * N π) := by fun_prop
  refine H.fn.ex _ P₁.cur (hFunProp.comp ρ₁.components2) (fun π x f h => ⟨f, degree_le_of_distBound H.functionDegree H.form h.1, h⟩)
    fun Γ₂ ρ₂ f hf => ?_
  have P₂ := pull P₁ ρ₂
  have t := ρ₁.components2.comp ρ₂.components2
  have hf' : uniformlyDefinableFunctions Γ₂ (ρ₂.pullback5 (ρ₁.pullback5 C)) (fun π => PointedCurveExistence (g (ρ₁.par (ρ₂.par π))) (n₀ (ρ₁.par (ρ₂.par π)))
      (n₁ (ρ₁.par (ρ₂.par π)))) fun π x j => extendByZeroAtWeight (f π x) j.1 j.2 := by simpa only [fillSegmentVertices_apply] using hf
  refine H.defs.implication (tower_submodules_generic_fiber_dist_bound H (e := fun π x => extendByZeroAtWeight (f π x)) P₂ (hg.comp t) (h₀.comp t) (h₁.comp t) (hN.comp t)
    hf') fun slot7 deltaAux h => ?_
  exact hR slot7 ((deltaAux.trans ρ₂).trans ρ₁) (fun π x => X _ (ρ₂.pt (deltaAux.pt x))) (fun π x => extendByZeroAtWeight (f _ (deltaAux.pt x)))
    (P₂.x.pull deltaAux) (hf'.pull deltaAux) h

end ArithmeticCore.Vojta.BranchDataConsequences

namespace ArithmeticCore.Vojta

open BranchDataConsequences

theorem curve_model_interface_of_inputs : curveRulesStatement := fun O H =>
  { model := tower_submodules_imported_model H
    branch := tower_submodules_exists_small_cover H
    exact := small_or_place_value_definable H
    progressionPlaces := place_range_definable H
    vanishing_weights := vanishing_weights H
    basis := tower_submodules_basis_condition H
    pair := pair_definable H O.val
    fixed := tower_submodules_generic_fiber_dist_bound H
    definable_exists_frame_family := definable_exists_frame_family H
    tower_submodules_polynomial_directions := tower_submodules_polynomial_directions H }

end ArithmeticCore.Vojta
