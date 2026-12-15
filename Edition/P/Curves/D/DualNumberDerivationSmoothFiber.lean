/- Reading edition
Converts derivations into ring maps to dual numbers and back, then proves curve points in
height-bounded families map to smooth points, giving the smooth fiber membership step.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



open CategoryTheory AlgebraicGeometry NodalFamily2

def derivationToDualNumberHom {A B k : Type} [CommRing A] [CommRing B] [Field k] [Algebra A B]
    [Algebra A k] [Algebra B k] [IsScalarTower A B k] (d : Derivation A B k) :
    B →+* DualNumber k where
  toFun b := TrivSqZeroExt.inl (algebraMap B k b) + TrivSqZeroExt.inr (d b)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' x y := by
    refine TrivSqZeroExt.ext (by simp) ?_
    rw [DualNumber.snd_mul]
    simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr, add_zero, zero_add]
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    ring
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' x y := TrivSqZeroExt.ext (by simp) (by simp)

def derivationOfDualNumberAlgHom {E R k : Type} [Field E] [CommRing R] [Field k] [Algebra E R]
    [Algebra R k] [Algebra E k] [IsScalarTower E R k] (μ : R →ₐ[E] DualNumber k)
    (h : ∀ r, (μ r).fst = algebraMap R k r) : Derivation E R k where
  toFun r := (μ r).snd
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change (μ (x * y)).snd = x • (μ y).snd + y • (μ x).snd
    rw [map_mul, DualNumber.snd_mul, h, h, Algebra.smul_def, Algebra.smul_def]
    ring

theorem smooth_at_curve_point_image (G : BaseIngredients) (rank : IndependentDerivationsAtDualisingZero) (tangent : DerivationDependence)
    (RationalFunctionLocalRings : LocalRingProperties) (hResidueLift3 : PointEvaluationProperties) (restrict : RestrictionProperty)
    (extend11 : AffineRegularFunctionsDedekind)
    (reducer : SmoothLocusProperties) (solver : AffineFiberEvaluationProperties) (Φ : NodalFamily2) (E : Type) [Field E]
    [CharZero E] (φ : Φ.RelativeHeightBounds E) (z : φ.C.X) : Φ.IsSmoothAt2 (φ.i z) := by
  obtain ⟨χ, hy⟩ := Φ.exists_chart_containing (φ.i z)
  rw [(reducer Φ).2.2 χ _ hy]
  by_contra hns
  push Not at hns
  have hgen : pointImage φ.q = φ.i (genericPoint φ.C.X) := (restrict φ.C.X Φ.X φ.i).1
  have hzMemU : z ∈ φ.i ⁻¹ᵁ χ.U := hy
  have hgU : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ χ.U :=
    ((genericPoint_spec φ.C.X).mem_open_set_iff (φ.i ⁻¹ᵁ χ.U).isOpen).2 ⟨z, trivial, hzMemU⟩
  have hq : pointImage φ.q ∈ χ.U := hgen ▸ hgU
  obtain ⟨hExistsRho, hRhoLift⟩ := solver Φ E φ χ.toAffineChartData
  obtain ⟨t, ρ, hR⟩ := hExistsRho hq
  obtain ⟨hG, hRhoProp, hLiftCond, hlift⟩ := hRhoLift t ρ hR
  set adjoinRho := Algebra.adjoin E (Set.range ρ) with hRBound
  let k : Type := φ.C.X.residueField z
  have hExistsResMap : ∃ residueMap12 : localRing2 z →+* k, ∀ f, residueMap12 f ≠ 0 ↔ IsUnitAt2 z f.1 := by
    have hFromSpecRes : pointImage (φ.C.X.fromSpecResidueField z) = z := Scheme.fromSpecResidueField_apply _ _
    obtain ⟨ψ, -, hψ⟩ := (hResidueLift3 φ.C.X k (φ.C.X.fromSpecResidueField z)).1
    have h : localRing2 z ≤ localRing2 (pointImage (φ.C.X.fromSpecResidueField z)) := by rw [hFromSpecRes]
    have hu : ∀ g, IsUnitAt2 (pointImage (φ.C.X.fromSpecResidueField z)) g ↔ IsUnitAt2 z g := by
      rw [hFromSpecRes]; simp
    exact ⟨ψ.comp (Subring.inclusion h), fun f => (hψ ⟨f.1, h f.2⟩).trans (hu _)⟩
  obtain ⟨residueMap12, hResMapNeZero⟩ := hExistsResMap
  have hle : ∀ r ∈ adjoinRho, r ∈ localRing2 z := by
    intro r hr
    have hr' : r ∈ regularFunctions (φ.i ⁻¹ᵁ χ.U) := by rw [← hLiftCond]; exact hr
    obtain ⟨h, a, rfl⟩ := hr'
    exact ((RationalFunctionLocalRings φ.C.X).2.2 _ h a z hzMemU).1
  let ev : adjoinRho →+* k :=
    { toFun := fun r => residueMap12 ⟨r.1, hle r.1 r.2⟩
      map_one' := residueMap12.map_one
      map_mul' := fun x y => residueMap12.map_mul ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩
      map_zero' := residueMap12.map_zero
      map_add' := fun x y => residueMap12.map_add ⟨x.1, hle _ x.2⟩ ⟨y.1, hle _ y.2⟩ }
  let ρ' : χ.toAffineChartData.B →+* adjoinRho := ρ.codRestrict adjoinRho (fun a => Algebra.subset_adjoin ⟨a, rfl⟩)
  let iR : Algebra adjoinRho k := ev.toAlgebra
  let instAlgEK : Algebra E k := (ev.comp (algebraMap E adjoinRho)).toAlgebra
  let instAlgBK : Algebra χ.toAffineChartData.B k := (ev.comp ρ').toAlgebra
  let iA : Algebra χ.toAffineChartData.A k :=
    ((ev.comp ρ').comp (algebraMap χ.toAffineChartData.A χ.toAffineChartData.B)).toAlgebra
  have : IsScalarTower E adjoinRho k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower χ.toAffineChartData.A χ.toAffineChartData.B k := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hMapDeltaZero : ∀ b, algebraMap χ.toAffineChartData.B k (χ.δ b) = 0 := by
    intro b
    have hloc := (RationalFunctionLocalRings Φ.X).2.2 χ.U χ.mem (χ.δ b) _ hy
    obtain ⟨f', hfProp, -, hu, -⟩ := (restrict φ.C.X Φ.X φ.i).2 z _ hloc.1
    obtain ⟨ψ, hψ, -⟩ := (hResidueLift3 Φ.X φ.C.field φ.q).1
    obtain ⟨_, h1⟩ := (hψ _ _).1 hfProp
    obtain ⟨_, h2⟩ := (hψ _ _).1 (hR.2.2 (χ.δ b))
    have hf' : f' = ρ (χ.δ b) := h1.symm.trans h2
    by_contra hNonzero
    apply hns b
    rw [← hloc.2, ← hu, hf']
    exact (hResMapNeZero _).1 hNonzero
  have hfst : ∀ x, ρ (algebraMap χ.toAffineChartData.A χ.toAffineChartData.B x) = algebraMap E φ.C.field (t x) :=
    fun x => RingHom.congr_fun hG.1 x
  have lift : ∀ d : Derivation χ.toAffineChartData.A χ.toAffineChartData.B k, ∃ D : Derivation E adjoinRho k,
      ∀ a, D (ρ' a) = d a := by
    intro d
    obtain ⟨μ, hμ⟩ := hlift (DualNumber k) (derivationToDualNumberHom d) (by
      refine RingHom.ext fun x => TrivSqZeroExt.ext ?_ ?_
      · simp only [RingHom.comp_apply, derivationToDualNumberHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr,
          add_zero,           TrivSqZeroExt.algebraMap_eq_inl']
        exact congrArg residueMap12 (Subtype.ext (hfst x))
      · simp only [RingHom.comp_apply, derivationToDualNumberHom, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
          zero_add,           TrivSqZeroExt.algebraMap_eq_inl', Derivation.map_algebraMap])
    have hμf : ∀ r, (μ r).fst = algebraMap adjoinRho k r := by
      rintro ⟨r, hr⟩
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        rw [hμ a]
        simp [derivationToDualNumberHom]
        rfl
      | algebraMap r =>
        change (μ (algebraMap E adjoinRho r)).fst = _
        rw [μ.commutes]
        rfl
      | add x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ + ⟨y, hy⟩)).fst = algebraMap adjoinRho k (⟨x, hx⟩ + ⟨y, hy⟩)
        rw [map_add, map_add, TrivSqZeroExt.fst_add, ihx, ihy]
      | mul x y hx hy ihx ihy =>
        change (μ (⟨x, hx⟩ * ⟨y, hy⟩)).fst = algebraMap adjoinRho k (⟨x, hx⟩ * ⟨y, hy⟩)
        rw [map_mul, map_mul, TrivSqZeroExt.fst_mul, ihx, ihy]
    refine ⟨derivationOfDualNumberAlgHom μ hμf, fun a => ?_⟩
    change (μ ⟨ρ a, _⟩).snd = d a
    rw [hμ a]
    simp [derivationToDualNumberHom]
  obtain ⟨d, d', u, f, hNonzero⟩ := rank _ _ χ.δ χ.dualising k hMapDeltaZero
  obtain ⟨D, hD⟩ := lift d
  obtain ⟨D', hD'⟩ := lift d'
  have hAdjoinSpec := (G.hHeightAux18 E φ.C.field (G.hKernelInput E φ.C).1 adjoinRho
    (extend11 E φ.C _ adjoinRho hRhoProp hLiftCond)).2
  have := tangent E adjoinRho k hAdjoinSpec D D' (ρ' u) (ρ' f)
  rw [hD, hD', hD, hD'] at this
  exact hNonzero this

theorem smooth_fiber_membership_step : SmoothFiberMembershipStep := by
  intro G rank tangent RationalFunctionLocalRings hResidueLift3 restrict extend11 reducer solver Φ E _ _ φ
  have key := smooth_at_curve_point_image G rank tangent RationalFunctionLocalRings hResidueLift3 restrict extend11
    reducer solver Φ E φ
  refine ⟨key, fun y hy => ?_⟩
  obtain ⟨w, hw, -⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := Φ.π) (g := φ.t) y
      (IsLocalRing.closedPoint E) hy
  have : φ.i (φ.isPullback.isoPullback.inv w) = y := by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.isoPullback_inv_fst, hw]
  exact this ▸ key _

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
