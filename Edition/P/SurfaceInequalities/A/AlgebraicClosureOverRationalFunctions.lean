/- Reading edition
Shows the curve coordinate is transcendental and that an algebraic extension stays
algebraic over the image of the simple adjunction, assembling the algebraic closure
statement over rational functions.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ArithmeticCore.ValuedFunctionFields IntermediateField

namespace ExtensionDerivationsOnAlgebraicClosure

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem x_ne_algebra_map3 (X : Frame Ω F) (c : Ω) : X.x ≠ algebraMap Ω F c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem transcendental_x [IsAlgClosed Ω] (X : Frame Ω F) : Transcendental Ω X.x := fun h => by
  have := isAlgebraic_adjoin_simple h.isIntegral
  obtain ⟨c, hc⟩ := adjoin_simple_eq_bot_iff.1 (eq_bot_of_isAlgClosed_of_isAlgebraic Ω⟮X.x⟯)
  exact x_ne_algebra_map3 X c hc.symm

theorem algebra_map_mem_adjoin_simple {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K] (x : F)
    (a : Ω⟮x⟯) : algebraMap F K a ∈ Ω⟮algebraMap F K x⟯ := by
  have h : (Ω⟮x⟯).map (IsScalarTower.toAlgHom Ω F K) = Ω⟮algebraMap F K x⟯ := by
    rw [adjoin_map, Set.image_singleton]
    rfl
  exact h ▸ (mem_map _).2 ⟨a, a.2, rfl⟩

theorem isAlgebraic_over_adjoin_image {K : Type} [Field K] [Algebra Ω K] [Algebra F K] [IsScalarTower Ω F K]
    [Algebra.IsAlgebraic F K] (x : F) [FiniteDimensional Ω⟮x⟯ F] :
    Algebra.IsAlgebraic Ω⟮algebraMap F K x⟯ K := by
  have := Algebra.IsAlgebraic.trans Ω⟮x⟯ F K
  let φ : Ω⟮x⟯ →+* Ω⟮algebraMap F K x⟯ :=
    (algebraMap Ω⟮x⟯ K).codRestrict Ω⟮algebraMap F K x⟯ (algebra_map_mem_adjoin_simple x)
  refine ⟨fun z => ?_⟩
  simpa using (Algebra.IsAlgebraic.isAlgebraic (R := Ω⟮x⟯) z).ringHom_of_comp_eq φ (RingHom.id K)
    φ.injective (by ext; rfl)

end ExtensionDerivationsOnAlgebraicClosure

open ExtensionDerivationsOnAlgebraicClosure in
theorem alg_closure_ratfunc_proof : ExtensionDerivationsOfBase := by
  intro k L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE
  have : IsAlgClosed Ω := IsCurveFunctionField.isAlgClosed2 (k := Ω) (F := F)
  have : CharZero Ω := IsCurveFunctionField.charZero3 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  obtain ⟨hfin, -⟩ := k.saturated_of_lift_base.poleDegree Ω F E.X.x (x_ne_algebra_map3 E.X)
  refine ⟨⟨inferInstance, inferInstance, inferInstance,
    (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 (transcendental_x E.X),
    isAlgebraic_over_adjoin_image E.X.x⟩, finrank_pos, ?_⟩
  obtain ⟨A, hA, -⟩ := k.saturated_of_lift_base.setupA F (AlgebraicClosure F) E.a
  obtain ⟨A', hA', -⟩ := k.saturated_of_lift_base.setupA F (AlgebraicClosure F) (E.X.D.restrictScalars ℤ)
  obtain ⟨d, hDMem, hLift, hlift⟩ := hE.lift
  have hA' : ∀ f, A' (algebraMap F _ f) = algebraMap F _ (E.X.D f) := hA'
  refine ⟨A, A', ⟨fun c => ?_, ?_, fun c => ?_, ?_⟩, fun f => ⟨hA f, hA' f⟩⟩
  · rw [mapConstant, IsScalarTower.algebraMap_apply Ω F, hA, hlift, hLift, map_zero, map_zero]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA, hlift, hDMem, map_one, map_one]
  · rw [IsScalarTower.algebraMap_apply Ω F, hA', Derivation.map_algebraMap, map_zero]
  · rw [hA', E.X.hD, map_one]

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
