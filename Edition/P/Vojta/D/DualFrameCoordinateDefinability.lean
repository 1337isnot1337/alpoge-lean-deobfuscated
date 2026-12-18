/- Reading edition
Defines dual coordinate data for frames relative to chosen places, proves their uniqueness
and definability, and introduces sized parameter records whose coordinate predicates are
definable with countable fibers. The record name `DualCoordinateParameters` states no orthogonality.
The name `Dual.positiveOrderInf` states an evaluation submatrix equal to one, with no
positive order or infimum. The name `vanishing_weights` states an evaluation bound.
The name `tower_submodules_holds_above` states definability of the holds above predicate,
with no tower of submodules. The name
`exists_dualising_nodal_derivation2` states a derivation map equality, with no existence
or nodal condition.
-/

import P.Vojta.D.DefinablePlaneModelsWithCountableFibers
import P.SurfaceInequalities.U.UltraproductUniformHeightBound

noncomputable section

namespace ArithmeticCore.Vojta.SegmentOutputBound2

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers PlaneModelFibers BogomolovMiyaokaYauTheory.ActiveKeysBounded.FrameGramIdentities
open scoped Classical

abbrev DualCoordIdx (r M : ℕ) : Type := Fin r × Fin M ⊕ Fin r × Fin M

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {r M : ℕ}

def Dual (X : Frame k K) (Q : Fin M → Place5 k K) (w : ℕ) (σ : Fin r → Fin M) (A : DualCoordIdx r M → k) (f : Fin r → K) :
    Prop := IsSectionBasis X w f ∧ (∀ t : Fin r × Fin r, A (.inl (t.1, σ t.2)) = (if t.1 = t.2 then 1 else 0 : ℕ)) ∧
  (∀ t, A (.inl t) = (Q t.2).val (f t.1)) ∧ ∀ t, A (.inr t) = (Q t.2).val (X.D (f t.1))

variable {X : Frame k K} {Q : Fin M → Place5 k K} {w : ℕ} {σ : Fin r → Fin M} {A A' : DualCoordIdx r M → k} {f f' : Fin r → K}

theorem Dual.positiveOrderInf (h : Dual X Q w σ A f) : (evaluationMatrix3 Q f).submatrix id σ = 1 := by
  ext i j
  refine (h.2.2.1 (i, σ j)).symm.trans ((h.2.1 (i, j)).trans ?_)
  simp [Matrix.one_apply]

variable [IsCurveFunctionField k K] {s L : ℕ} {b : Fin s → k} (hb : GoodReductionData X b) (hw : 0 < w) (hL : IsEvaluationBound X s w L)
  (hQ : Set.range Q = progressionPlaces X b L)
include hb hw hL hQ

theorem Dual.coordinates_unique (pointBounds5 : PointBounds2) (h : Dual X Q w σ A f) (h' : Dual X Q w σ A' f') : A = A' := by
  choose g hg using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h.1.2 ▸ IsSectionBasis.mem_of_inputs h'.1 i)
  have e := ((pointBounds5 k K X s b hb L w M Q r f hw hL hQ (IsSectionBasis.mem_of_inputs h.1)).2.1 r (.of g)).1
  simp only [Matrix.of_apply, hg] at e
  have e1 : Matrix.of g = 1 := by
    rw [← h'.positiveOrderInf, e, Matrix.submatrix_mul _ _ id id σ Function.bijective_id, h.positiveOrderInf]
    simp
  obtain rfl : f = f' := funext fun i => by
    have this (j : Fin r) : g i j = if i = j then 1 else 0 := (congrFun (congrFun e1 i) j).trans Matrix.one_apply
    simp [← hg i, this]
  funext t
  rcases t with t | t
  exacts [(h.2.2.1 t).trans (h'.2.2.1 t).symm, (h.2.2.2 t).trans (h'.2.2.2 t).symm]

theorem exists_dual (no : CyclicGraphData.MatchedGenerated) (h : IsSectionBasis X w f) : ∃ (σ : Fin r → Fin M) (A : DualCoordIdx r M → k) (f : Fin r → K),
    Dual X Q w σ A f := by
  obtain ⟨σ, f, h1, h2⟩ := (no k K X s b hb L w M Q r f hw hL hQ (IsSectionBasis.mem_of_inputs h) h).1
  refine ⟨σ, Sum.elim (fun t => (Q t.2).val (f t.1)) fun t => (Q t.2).val (X.D (f t.1)), f, h1, fun t => ?_,
    fun _ => rfl, fun _ => rfl⟩
  refine (congrFun (congrFun h2 t.1) t.2).trans ?_
  simp [Matrix.one_apply]

omit hb hL hQ in
theorem Dual.lift (sp : HasBoundedFibers.BoxEstimates) {k' K' : Type} [Field k'] [Field K'] [Algebra k' K'] [IsCurveFunctionField k' K']
    {φ : k →+* k'} {j : K →+* K'} {X' : Frame k' K'} {pl : Place5 k K → Place5 k' K'} (hx : X'.x = j X.x)
    (hl : EventuallyGeneratingHom (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) fun _ => j)
    (hσ : PlaceSpecialization2 (pure () : Ultrafilter Unit) (F := fun _ => K') (fun _ => φ) (fun _ => j) fun _ => pl)
    (hg : 2 ≤ genus2 k K) (h : Dual X Q w σ A f) :
    Dual X' (fun i => pl (Q i)) w σ (fun t => φ (A t)) fun i => j (f i) := by
  have val (P) (u : K) : (pl P).val (j u) = φ (P.val u) := (hσ.val P u).exists.choose_spec
  have exists_dualising_nodal_derivation2 (u : K) : X'.D (j u) = j (X.D u) := by
    have : X'.D (j u) = j (X.D u) * X'.D (j X.x) :=
      (sp.deriv _ _ _ _ _ _ _ _ hl X (fun _ => X'.D) u).exists.choose_spec
    rwa [← hx, X'.hD, mul_one] at this
  exact ⟨((sp.forms2 _ _ _ _ _ _ _ _ hl X (fun _ => X') _ (.of_forall fun _ => hx) hσ w).2 hg hw r f
    h.1).exists.choose_spec,
      fun t => by simp only [h.2.1 t, map_natCast], fun t => by simp only [h.2.2.1 t, val],
      fun t => by simp only [h.2.2.2 t, exists_dualising_nodal_derivation2, val]⟩

end

theorem dual_coords_definable (formInputs : EffectiveFormInputs) (wl : CurveDefinabilityRules) {Γ : GaussianRayAgreement} {C X s b} {r M : Γ.P → ℕ} (w : ℕ) {A Q}
    (σ : ∀ π, Fin (r π) → Fin (M π)) (h : BasePointFreePencilTrick Γ C X s b) (hr : ShiftChainCondition r) (hM : ShiftChainCondition M)
    (hA : IsDefinableFamily Γ (fun π => DualCoordIdx (r π) (M π)) A) (hQ : uniformlyDefinablePlaces Γ C (fun π => Fin (M π)) Q) :
    UniformlyDefinable Γ fun π x => ∃ f, Dual (X π x) (Q π x) w (σ π) (A π x) f := by
  obtain ⟨g, tg, hg⟩ := formInputs.fn.inverse4 h.cur
  obtain ⟨e, heMem, he⟩ := h.x.1
  refine formInputs.fn.ex (W := fun π => Fin (r π)) (R := fun π x f => Dual (X π x) (Q π x) w (σ π) (A π x) f)
    (fun π => w * (2 * g π + 2 * e π)) h.cur (by fun_prop) (fun π x f hf => ⟨f, fun i => ?_, hf⟩) fun Γ' ρ f hf => ?_
  · refine ((formInputs.form ℂ _).form _ w _ (IsSectionBasis.mem_of_inputs hf.1 i)).trans ?_
    have := hg π x
    have := he π x
    gcongr
  have p := pull h ρ
  have fr := IsAdmissible8.fin (hr.comp ρ.components2)
  have hMChain := IsAdmissible8.fin (hM.comp ρ.components2)
  refine formInputs.defs.and (wl.basis p (.const w) (hr.comp ρ.components2) hf) (formInputs.defs.and
    (formInputs.defs.forallIndex (fr.abelianProd fr) fun Γ'' υ t => formInputs.liftData5.eq ((hA.pull ρ).pullback4 υ fun π => .inl ((t π).1, σ _ (t π).2))
      (formInputs.liftData5.nat ((ShiftChainCondition.const 1).of_le2 fun π => by split_ifs <;> simp)))
    (formInputs.defs.and (definable_place_value_table formInputs p.cur fr hMChain (sub2 (hA.pull ρ) fun _ t => .inl t) (hQ.pull ρ) hf)
      (definable_place_value_table formInputs (f := fun π x i => (X _ (ρ.pt x)).D (f π x i)) p.cur fr hMChain (sub2 (hA.pull ρ) fun _ t => .inr t)
        (hQ.pull ρ) (uniformlyDefinableFunctions.intro fun Γ'' υ i => formInputs.fn.exists_dualising_nodal_derivation2 (p.cur.pull υ) (p.x.pull υ) (hf.pullback4 υ i)))))

structure DualCoordinateParameters where
  (g n N s M : ℕ)
  ε : ℝ
  σ₁ : Fin g → Fin M
  σ₂ : Fin (dim g 2) → Fin M
  σ₃ : Fin (dim g 7) → Fin M
  σ₄ : Fin (dim g 17) → Fin M

instance : HasSize DualCoordinateParameters := ⟨fun π => π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹⟩

theorem size_orthogonal_eq (π : DualCoordinateParameters) : sz π = π.g + π.n + π.N + π.s + π.M + sz π.ε⁻¹ := rfl

theorem components2 {P : Type} [HasSize P] {ρ : P → DualCoordinateParameters} (h : ShiftChainCondition ρ) : (ShiftChainCondition fun π => (ρ π).g) ∧ (ShiftChainCondition fun π => (ρ π).n) ∧
    (ShiftChainCondition fun π => (ρ π).N) ∧ (ShiftChainCondition fun π => (ρ π).s) ∧ (ShiftChainCondition fun π => (ρ π).M) ∧ ShiftChainCondition fun π => (ρ π).ε⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.of_sz_le fun π => by simp only [size_orthogonal_eq, sz_nat]; omega

abbrev CoordIndex (π : DualCoordinateParameters) : Type := (Box π.n ⊕ Fin π.s) ⊕ Fin π.M ⊕ (DualCoordIdx π.g π.M ⊕ DualCoordIdx (dim π.g 2) π.M) ⊕
  DualCoordIdx (dim π.g 7) π.M ⊕ DualCoordIdx (dim π.g 17) π.M

def coordinateSelectors (π : DualCoordinateParameters) : FrameEvaluationMatrices (CoordIndex π) π.g π.s π.M := ⟨fun i => .inl (.inr i), fun j => .inr (.inl j),
  .of fun i j => .inr (.inr (.inl (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inl (.inr (.inl (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inl (.inl (i, j))))), .of fun i j => .inr (.inr (.inr (.inl (.inr (i, j))))),
  .of fun i j => .inr (.inr (.inr (.inr (.inl (i, j)))))⟩

section
variable (π : DualCoordinateParameters) {k K : Type} [Field k] [Field K] [Algebra k K] (y : CoordIndex π → k) (X : Frame k K)

def HasDualPlaceData (Q : Fin π.M → Place5 k K) : Prop :=
  EnumeratesPlacesWithValues X (fun i => y (.inl (.inr i))) (33 * π.N ^ 2) (fun j => y (.inr (.inl j))) Q ∧
    (∃ f, Dual X Q 1 π.σ₁ (fun t => y (.inr (.inr (.inl (.inl t))))) f) ∧
    (∃ f, Dual X Q 2 π.σ₂ (fun t => y (.inr (.inr (.inl (.inr t))))) f) ∧
    (∃ f, Dual X Q 7 π.σ₃ (fun t => y (.inr (.inr (.inr (.inl t))))) f) ∧
    ∃ f, Dual X Q 17 π.σ₄ (fun t => y (.inr (.inr (.inr (.inr t))))) f

variable {π y X}

theorem vanishing_weights {s N : ℕ} (h : indexWeight X + s ≤ N) : IsEvaluationBound X s 32 (33 * N ^ 2) :=
  le_trans (vanishing_weights_of_index_le h 32).1 (by nlinarith [Nat.le_mul_self N])

theorem HasDualPlaceData.exists_compatible_data {z e Q} (hf : IsNormalizedFrameData π.g 2 2 π.N π.N z X (fun i => y (.inl (.inr i))) e) (h : HasDualPlaceData π y X Q) :
    ∃ D : FrameEvaluationData k K π.g π.s π.M, D.IsWellFormed (33 * π.N ^ 2) ∧ (coordinateSelectors π).map y = D.evaluationMatrices ∧ D.X = X := by
  obtain ⟨h0, ⟨f₁, h₁⟩, ⟨f₂, h₂⟩, ⟨f₃, h₃⟩, f₄, h₄⟩ := h
  refine ⟨⟨X, _, Q, f₁, f₂, f₃, f₄⟩, ⟨hf.low.1, hf.genus2, hf.branch, h0.1, vanishing_weights hf.card, h₁.1, h₂.1, h₃.1, h₄.1⟩, ?_, rfl⟩
  simp only [coordinateSelectors, FrameEvaluationMatrices.map, FrameEvaluationData.evaluationMatrices, FrameEvaluationMatrices.mk.injEq, true_and]
  exact ⟨funext h0.2, Matrix.ext fun i j => h₁.2.2.1 (i, j), Matrix.ext fun i j => h₂.2.2.1 (i, j),
    Matrix.ext fun i j => h₃.2.2.1 (i, j), Matrix.ext fun i j => h₃.2.2.2 (i, j), Matrix.ext fun i j => h₄.2.2.1 (i, j)⟩

end

def HoldsAbove (π : DualCoordinateParameters) (y : CoordIndex π → ℂ) (C : PlaneCurveField) : Prop := ∃ X e,
  IsNormalizedFrameData π.g 2 2 π.N π.N C.z X (fun i => y (.inl (.inr i))) e ∧ ∃ Q, HasDualPlaceData π y X Q

theorem tower_submodules_holds_above (formInputs : EffectiveFormInputs) (wl : CurveDefinabilityRules) (Γ : GaussianRayAgreement) (ρ : Γ.P → DualCoordinateParameters) (y : ∀ π, Γ.X π → CoordIndex (ρ π) → ℂ) (C)
    (h : ShiftChainCondition ρ) (hy : IsDefinableFamily Γ (fun π => CoordIndex (ρ π)) y) (hC : UniformlyFilteredDefinable Γ C) :
    UniformlyDefinable Γ fun π x => HoldsAbove (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, hN, hs, hM, -⟩ := components2 h
  refine wl.definable_exists_frame_family (n₀ := fun _ => 2) (n₁ := fun _ => 2) (R := fun π x X _ => ∃ Q, HasDualPlaceData (ρ π) (y π x) X Q) hC hs
    (sub2 hy fun _ i => .inl (.inr i)) hg (.const 2) (.const 2) hN fun Γ' τ X e hX he _ => ?_
  have p : BasePointFreePencilTrick Γ' (τ.pullback5 C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.components2, sub2 (hy.pull τ) fun _ i => .inl (.inr i)⟩
  refine formInputs.pl.ex p.cur (.fin (hM.comp τ.components2)) fun Γ'' υ Q hQ => ?_
  have t := τ.components2.comp υ.components2
  have hy' := (hy.pull τ).pull υ
  have p' := pull p υ
  have d (w : ℕ) := (ShiftChainCondition.const (2 * w - 1)).mul (ShiftChainCondition.sub2 (g := fun _ => 1) (hg.comp t))
  exact formInputs.defs.and (definable_place_enumeration formInputs wl p' ((ShiftChainCondition.const 33).mul ((hN.comp t).pow (.const 2))) (hM.comp t)
    (sub2 hy' fun _ j => .inr (.inl j)) hQ) <| formInputs.defs.and
    (dual_coords_definable formInputs wl 1 _ p' (hg.comp t) (hM.comp t) (sub2 hy' fun _ t => .inr (.inr (.inl (.inl t)))) hQ) <| formInputs.defs.and
    (dual_coords_definable formInputs wl 2 _ p' (d 2) (hM.comp t) (sub2 hy' fun _ t => .inr (.inr (.inl (.inr t)))) hQ) <| formInputs.defs.and
    (dual_coords_definable formInputs wl 7 _ p' (d 7) (hM.comp t) (sub2 hy' fun _ t => .inr (.inr (.inr (.inl t)))) hQ)
    (dual_coords_definable formInputs wl 17 _ p' (d 17) (hM.comp t) (sub2 hy' fun _ t => .inr (.inr (.inr (.inr t)))) hQ)

theorem uniform_box_bound_holds_above (pointBounds5 : PointBounds2) (hRigid2 : DirectionalRigidity) (π : DualCoordinateParameters) (C : PlaneCurveField) : HasUniformBoxBound .inl fun y => HoldsAbove π y C := fun c => by
  have one (X : Frame ℂ C.K) (Q) : {y | (∃ e, IsNormalizedFrameData π.g 2 2 π.N π.N C.z X (fun i => c (.inr i)) e) ∧ HasDualPlaceData π y X Q ∧
      y ∘ .inl = c}.Subsingleton := by
    rintro y ⟨⟨e, hf⟩, ⟨h0, ⟨_, h₁⟩, ⟨_, h₂⟩, ⟨_, h₃⟩, _, h₄⟩, rfl⟩ y' ⟨-, ⟨hPlaceData, ⟨_, h₁'⟩, ⟨_, h₂'⟩, ⟨_, h₃'⟩, _, hDualWeight17⟩, hc⟩
    have hEvalBound := vanishing_weights hf.card
    funext v
    rcases v with t | t | (t | t) | t | t
    exacts [(congrFun hc t).symm, (h0.2 t).trans (hPlaceData.2 t).symm,
      congrFun (h₁.coordinates_unique hf.branch (by omega) (hEvalBound.mono (by omega)) h0.1 pointBounds5 h₁') t,
      congrFun (h₂.coordinates_unique hf.branch (by omega) (hEvalBound.mono (by omega)) h0.1 pointBounds5 h₂') t,
      congrFun (h₃.coordinates_unique hf.branch (by omega) (hEvalBound.mono (by omega)) h0.1 pointBounds5 h₃') t,
      congrFun (h₄.coordinates_unique hf.branch (by omega) (hEvalBound.mono (by omega)) h0.1 pointBounds5 hDualWeight17) t]
  refine ((hRigid2 ℂ C.K C.z π.g 2 2 π.N π.s).1.biUnion fun X _ =>
    (countable_tuples_with_range (progressionPlaces X (fun i => c (.inr i)) (33 * π.N ^ 2)) π.M).biUnion fun Q _ => (one X Q).countable).mono ?_
  rintro y ⟨⟨X, e, h1, Q, h2⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  exact Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion (x := Q) h2.1.1 ⟨⟨e, h1⟩, h2, rfl⟩)

end ArithmeticCore.Vojta.SegmentOutputBound2
