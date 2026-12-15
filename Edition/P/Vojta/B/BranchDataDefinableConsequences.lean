/- Reading edition
Derives from bounded branch data that ranges, place values, place sets, adjusted log sums,
profile moments, and pairings are definable, together with simple bounds for finite index
types.
-/

import P.Vojta.B.BranchDataDegreeAndResidueBounds

noncomputable section

namespace ArithmeticCore.Vojta.BranchDataConsequences

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open scoped Classical

variable {Γ Γ' : GaussianRayAgreement} {C : ∀ π, Γ.X π → PlaneCurveField} {X : ∀ π x, Frame ℂ (C π x).K} {s : Γ.P → ℕ}
  {b : ∀ π, Γ.X π → Fin (s π) → ℂ}

theorem pull (P : Vojta.BasePointFreePencilTrick Γ C X s b) (ρ : Hom Γ' Γ) : Vojta.BasePointFreePencilTrick Γ' (ρ.pullback5 C) (fun _ x => X _ (ρ.pt x))
    (fun π => s (ρ.par π)) fun _ x => b _ (ρ.pt x) :=
  ⟨P.cur.pull ρ, P.x.pull ρ, P.card.comp ρ.components2, P.parameterCoords.pull ρ⟩

theorem fin_val_bounded {P : Type} [HasSize P] {n : P → ℕ} (h : ShiftChainCondition n) (j : ∀ π, Fin (n π + 1)) : ShiftChainCondition fun π => (j π : ℕ) :=
  h.of_le2 fun π => Nat.le_of_lt_succ (j π).2

theorem few_fin_succ {P : Type} [HasSize P] {n : P → ℕ} (h : ShiftChainCondition n) : IsAdmissible8 fun π => Fin (n π + 1) :=
  .fin (h.add (.const 1))

theorem card_univ_bounded {P : Type} [HasSize P] {n : P → ℕ} (h : ShiftChainCondition n) :
    ShiftChainCondition fun π => (Finset.univ : Finset (Fin (n π))).card := by simpa using h

variable (H : EffectiveFormInputs)
include H

theorem tower_submodules_imported_model {n : Γ.P → ℕ} {a} (hC : UniformlyFilteredDefinable Γ C) (hn : ShiftChainCondition n)
    (ha : IsDefinableFamily Γ (fun π => Fin (n π + 1) × Fin (n π + 1)) a) : UniformlyDefinable Γ fun π x => ImportedModel (a π x) (C π x).z := by
  have hFewSucc := (few_fin_succ hn).abelianProd (few_fin_succ hn)
  refine H.defs.and ?_ (H.fn.eq hC (H.fn.sum hC hFewSucc (uniformlyDefinableFunctions.intro fun Γ' ρ t => ?_)) (H.fn.zero hC))
  · refine UniformlyDefinable.congr (R := fun π x => ∃ t, a π x t ≠ 0) ?_ fun π x => Function.ne_iff
    exact H.defs.existsIndex hFewSucc fun Γ' ρ t => H.liftData5.ne (ha.pullback4 ρ t) H.liftData5.zero
  · have c := hC.pull ρ
    have hn' := hn.comp ρ.components2
    exact H.fn.smul c (ha.pullback4 ρ t) (H.fn.mul c (H.fn.pow c (H.fn.gen (fun _ => 0) c) (fin_val_bounded hn' fun π => (t π).1))
      (H.fn.pow c (H.fn.gen (fun _ => 1) c) (fin_val_bounded hn' fun π => (t π).2)))

theorem definable_value_mem_range (P : Vojta.BasePointFreePencilTrick Γ C X s b) {a} (ha : IsDefinableValue Γ a) : UniformlyDefinable Γ fun π x => a π x ∈ Set.range (b π x) :=
  H.defs.existsIndex (R := fun π x i => b π x i = a π x) (.fin P.card) fun _ ρ i => H.liftData5.eq (P.parameterCoords.pullback4 ρ i) (ha.pull ρ)

theorem tower_submodules_exists_small_cover (P : Vojta.BasePointFreePencilTrick Γ C X s b) : UniformlyDefinable Γ fun π x => GoodReductionData (X π x) (b π x) := by
  refine UniformlyDefinable.congr (R := fun π x => (∀ t : Fin (s π) × Fin (s π), b π x t.1 = b π x t.2 → t.1 = t.2) ∧ 2 ≤ s π ∧
    ∀ y : Place5 ℂ (C π x).K, (y.OrderAtLeast3 0 (X π x).x → ¬(X π x).K y = 0 → y.val (X π x).x ∈ Set.range (b π x)) ∧
      y.OrderAtLeast3 (-1) (X π x).x) ?_ fun π x => ⟨fun h => ⟨fun t e => h.inj e, h.two, fun y => ⟨h.ramificationIndex y, h.inf y⟩⟩,
        fun h => ⟨fun i j => h.1 (i, j), h.2.1, fun y => (h.2.2 y).1, fun y => (h.2.2 y).2⟩⟩
  refine H.defs.and (H.defs.forallIndex (.abelianProd (.fin P.card) (.fin P.card)) fun Γ' ρ t => ?_)
    (H.defs.and (H.defs.pure _) (H.pl.existsScalar P.cur fun Γ' ρ Q hQ => ?_))
  · exact H.defs.imp (H.liftData5.eq (P.parameterCoords.pullback4 ρ fun π => (t π).1) (P.parameterCoords.pullback4 ρ fun π => (t π).2)) (H.defs.pure _)
  · have P' := pull P ρ
    exact H.defs.and (H.defs.imp (H.pl.ge P'.cur (.const 0) hQ P'.x) (H.defs.imp
      (H.defs.not (H.pl.hRootBound2 P'.cur P'.x hQ)) (definable_value_mem_range H P' (H.pl.val P'.cur hQ P'.x))))
      (H.pl.ge P'.cur (.const (-1)) hQ P'.x)

theorem small_or_place_value_definable {N : Γ.P → ℕ} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hN : ShiftChainCondition N) :
    UniformlyDefinable Γ fun π x => IsSmallOrPlaceValue (N π) (X π x) (b π x) := by
  unfold IsSmallOrPlaceValue
  refine H.defs.forallIndex (.fin P.card) fun Γ' ρ i => ?_
  have P' := pull P ρ
  have hb := P.parameterCoords.pullback4 ρ i
  refine H.defs.or (H.defs.existsBoundedNat (hN.comp ρ.components2) fun Γ'' ρ' n hn => H.liftData5.eq (hb.pull ρ') (H.liftData5.nat hn))
    (H.pl.forallScalar P'.cur fun Γ'' ρ' Q hQ => ?_)
  have P'' := pull P' ρ'
  exact H.defs.and (H.pl.ge P''.cur (.const 0) hQ P''.x) (H.defs.and (H.defs.not (H.pl.hRootBound2 P''.cur P''.x hQ))
    (H.liftData5.eq (H.pl.val P''.cur hQ P''.x) (hb.pull ρ')))

theorem place_range_definable {L M : Γ.P → ℕ} {Q} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hL : ShiftChainCondition L) (hM : ShiftChainCondition M)
    (hQ : uniformlyDefinablePlaces Γ C (fun π => Fin (M π)) Q) : UniformlyDefinable Γ fun π x => Set.range (Q π x) = progressionPlaces (X π x) (b π x) (L π) := by
  refine UniformlyDefinable.congr (R := fun π x => ∀ y : Place5 ℂ (C π x).K, (∃ j, Q π x j = y) ↔ y.OrderAtLeast3 0 (X π x).x ∧
    ¬y.val (X π x).x ∈ Set.range (b π x) ∧ ∃ t : Fin (s π) × Fin (s π) × Fin (L π + 1),
      y.val (X π x).x = b π x t.1 + (t.2.2 : ℕ) * (b π x t.2.1 - b π x t.1)) ?_ fun π x => ?_
  · refine H.pl.existsScalar P.cur fun Γ' ρ y hy => ?_
    have P' := pull P ρ
    have hWitness := H.pl.val P'.cur hy P'.x
    have hL' := hL.comp ρ.components2
    refine H.defs.iff (H.defs.existsIndex (.fin (hM.comp ρ.components2)) fun Γ'' ρ' j => ?_) (H.defs.and
      (H.pl.ge P'.cur (.const 0) hy P'.x) (H.defs.and (H.defs.not (definable_value_mem_range H P' hWitness))
        (H.defs.existsIndex (.abelianProd (.fin P'.card) (.abelianProd (.fin P'.card) (few_fin_succ hL'))) fun Γ'' ρ' t => ?_)))
    · exact H.pl.eq (P'.cur.pull ρ') ((hQ.pull ρ).pullback4 ρ' j) (hy.pull ρ')
    · have h1 := P'.parameterCoords.pullback4 ρ' fun π => (t π).1
      exact H.liftData5.eq (hWitness.pull ρ') (H.liftData5.add h1 (H.liftData5.mul (H.liftData5.nat (fin_val_bounded (hL'.comp ρ'.components2)
        fun π => (t π).2.2)) (H.liftData5.sub (P'.parameterCoords.pullback4 ρ' fun π => (t π).2.1) h1)))
  · rw [Set.ext_iff]
    refine forall_congr' fun y => iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
    exact ⟨fun ⟨i, j, l, h, e⟩ => ⟨(i, j, ⟨l, Nat.lt_succ_of_le h⟩), e⟩,
      fun ⟨t, e⟩ => ⟨t.1, t.2.1, t.2.2, Nat.le_of_lt_succ t.2.2.2, e⟩⟩

theorem vanishing_weights {w L : Γ.P → ℕ} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hL : ShiftChainCondition L) :
    UniformlyDefinable Γ fun π x => IsEvaluationBound (X π x) (s π) (w π) (L π) := by
  refine UniformlyDefinable.congr (R := fun π x => ∃ d ≤ L π, functionDegree ℂ (X π x).x ≤ d ∧ s π * w π * d + s π + d ≤ L π) ?_
    fun π x => by rw [vanishing_weights_iff_exists_degree_bound, degree_frame_x_eq_index_weight H.functionDegree]
  exact H.defs.existsBoundedNat hL fun Γ' ρ d hd => H.defs.and (H.pl.pull_le (P.cur.pull ρ) hd (P.x.pull ρ)) (H.defs.pure _)

theorem tower_submodules_basis_condition {w r : Γ.P → ℕ} {f} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hw : ShiftChainCondition w) (hr : ShiftChainCondition r)
    (hf : uniformlyDefinableFunctions Γ C (fun π => Fin (r π)) f) : UniformlyDefinable Γ fun π x => IsSectionBasis (X π x) (w π) (f π x) :=
  H.defs.and (H.fn.indep P.cur (.fin hr) hf) (H.pl.forms2 P.cur P.x hw (.fin hr) hf)

theorem adjusted_log_sum_definable (P : Vojta.BasePointFreePencilTrick Γ C X s b) {c} (hc : IsDefinableValue Γ c) {ψ : ∀ π x, Place5 ℂ (C π x).K → ℂ}
    (h : ∀ (Γ' : GaussianRayAgreement) (ρ : Hom Γ' Γ) Q, definablePlaceFamily Γ' (ρ.pullback5 C) Q → IsDefinableValue Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) :
    IsDefinableValue Γ fun π x => fiberSum (X π x) (c π x) (ψ π x) :=
  H.pl.fiberSum P.cur (H.fn.sub P.cur P.x (H.fn.const P.cur hc)) (fun _ _ => sub_ne_zero.2 (frame_x_ne_algebra_map _ _)) h

theorem profile_moment_definable (P : Vojta.BasePointFreePencilTrick Γ C X s b) {l m n : Γ.P → ℕ} (hl : ShiftChainCondition l) (hm : ShiftChainCondition m) (hn : ShiftChainCondition n) {φ}
    (hφ : definableFunctionFamily Γ C φ) : IsDefinableValue Γ fun π x => weightedFiberMoment (X π x) (C π x).z (l π, m π, n π) (φ π x) := by
  refine adjusted_log_sum_definable H P (H.liftData5.nat hl) (ψ := fun π x y => y.val (φ π x) * y.val ((C π x).z 0) ^ m π *
    y.val ((C π x).z 1) ^ n π) fun Γ' ρ Q hQ => ?_
  have c := P.cur.pull ρ
  exact H.liftData5.mul (H.liftData5.mul (H.pl.val c hQ (hφ.pull ρ)) (H.liftData5.pow (H.pl.val c hQ (H.fn.gen (fun _ => 0) c))
    (hm.comp ρ.components2))) (H.liftData5.pow (H.pl.val c hQ (H.fn.gen (fun _ => 1) c)) (hn.comp ρ.components2))

theorem pair_definable (hWitness : Val.BoxEstimates) {u φ} (P : Vojta.BasePointFreePencilTrick Γ C X s b) (hu : IsDefinableFamily Γ (fun π => Fin (s π)) u)
    (hφ : definableFunctionFamily Γ C φ) (h : ∀ π x, GoodReductionData (X π x) (b π x) ∧ φ π x ∈ (X π x).R 2 0) :
    IsDefinableValue Γ fun π x => pair2 (X π x) (b π x) (u π x) (φ π x) := by
  refine H.liftData5.graph fun Γ₁ ρ₁ a ha => UniformlyDefinable.congr ?_ fun π x => pair_eq_iff_exists_residues hWitness (h _ _).1 (h _ _).2 _ _
  refine H.defs.forallFunction fun Γ₂ ρ₂ r hr => ?_
  have P₂ := pull (pull P ρ₁) ρ₂
  have huPulled := (hu.pull ρ₁).pull ρ₂
  have φ₂ := (hφ.pull ρ₁).pull ρ₂
  refine H.defs.and (H.defs.existsScalar fun slot7 deltaAux c hc => ?_) (H.liftData5.eq (ha.pull ρ₂)
    (H.liftData5.sum (card_univ_bounded P₂.card) fun slot7 deltaAux i _ => H.liftData5.mul (huPulled.pullback4 deltaAux i) (hr.pullback4 deltaAux i)))
  have P₃ := pull P₂ deltaAux
  refine H.defs.imp (H.defs.not (definable_value_mem_range H P₃ hc)) (H.liftData5.eq (adjusted_log_sum_definable H P₃ hc fun slotIdx2 hIdx2 Q hQ => ?_)
    (H.liftData5.sum (card_univ_bounded P₃.card) fun slotIdx2 hIdx2 i _ => ?_))
  · exact H.pl.val (P₃.cur.pull hIdx2) hQ ((φ₂.pull deltaAux).pull hIdx2)
  · exact H.liftData5.div ((hr.pull deltaAux).pullback4 hIdx2 i) (H.liftData5.sub (hc.pull hIdx2) (P₃.parameterCoords.pullback4 hIdx2 i))

theorem tower_submodules_polynomial_directions {r n' a : Γ.P → ℕ} {u : ∀ π, Γ.X π → Fin (r π) → Fin (s π) → ℂ}
    (p : ∀ π, Fin (n' π) → MvPolynomial (Fin (s π)) ℤ) (hs : ShiftChainCondition s) (hr : ShiftChainCondition r) (hn : ShiftChainCondition n') (ha : ShiftChainCondition a)
    (hp : ∀ π j, polynomialSize3 (p π j) ≤ a π) (hb : IsDefinableFamily Γ (fun π => Fin (s π)) b)
    (hu : IsDefinableFamily Γ (fun π => Fin (r π) × Fin (s π)) fun π x j => u π x j.1 j.2) :
    UniformlyDefinable Γ fun π x => IsTangentCondition (p π) (b π x) (u π x) := by
  have d : IsDefinableFamily Γ (fun π => Fin (n' π) × Fin (s π)) fun π x j =>
      MvPolynomial.aeval (b π x) (MvPolynomial.pderiv j.2 (p π j.1)) := IsDefinableFamily.intro fun Γ' ρ j =>
    H.liftData5.aeval _ (((ha.add (ha.mul ha)).comp ρ.components2).of_le2 fun π => integralSize_pderiv_le _ _ (hp _ _)) (hb.pull ρ)
  unfold IsTangentCondition
  refine H.defs.and (H.defs.pure _) (H.defs.and (H.liftData5.indep (.fin hr) (.fin hs) hu) (H.defs.and
    (H.liftData5.indep (.fin hn) (.fin hs) d) (H.defs.forallIndex (.fin hn) fun Γ₁ ρ₁ j => ?_)))
  refine H.defs.and (H.liftData5.eq (H.liftData5.aeval _ ((ha.comp ρ₁.components2).of_le2 fun π => hp _ _) (hb.pull ρ₁)) H.liftData5.zero)
    (H.defs.forallIndex (.fin (hr.comp ρ₁.components2)) fun Γ₂ ρ₂ l => ?_)
  refine H.liftData5.eq (H.liftData5.sum (card_univ_bounded ((hs.comp ρ₁.components2).comp ρ₂.components2)) fun slot7 deltaAux i _ => ?_) H.liftData5.zero
  exact H.liftData5.mul (((hu.pull ρ₁).pull ρ₂).pullback4 deltaAux fun π => (l _, i π))
    (((d.pull ρ₁).pull ρ₂).pullback4 deltaAux fun π => (j _, i π))

end ArithmeticCore.Vojta.BranchDataConsequences
