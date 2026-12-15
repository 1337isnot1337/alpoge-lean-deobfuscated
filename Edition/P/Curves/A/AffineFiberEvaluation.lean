/- Reading edition
Shows family pieces pull back to affine pushout squares, records section values at generic
and field points, and evaluates piece generators at curve points to prove affine fiber
evaluation.
-/

import P.Curves.W.WeightedCopyIngredientChain

noncomputable section

namespace ArithmeticCore.SmoothCurveData.WeightedCopyFamily



open CategoryTheory AlgebraicGeometry NodalFamily2
theorem pullback_piece_affine_pushout {Φ : NodalFamily2} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E) (P : Φ.AffineChartData)
    (hV : ⊤ ≤ φ.t ⁻¹ᵁ P.V) :
    IsAffineOpen (φ.i ⁻¹ᵁ P.U) ∧
    IsPushout (Φ.π.appLE P.V P.U P.le) (φ.t.appLE P.V ⊤ hV)
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl) (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top) := by
  have H := Scheme.Hom.isPullback_resLE φ.isPullback (US := P.V) (UT := ⊤) (UX := P.U) hV P.le
    (UY := φ.i ⁻¹ᵁ P.U) (by simp)
  have : IsAffine P.U := P.affine
  have : IsAffine P.V := P.affineV
  have : IsAffine (⊤ : (Spec (.of E)).Opens) := isAffineOpen_top _
  refine ⟨IsAffine.of_isPullback H, ?_⟩
  have : IsAffine (φ.i ⁻¹ᵁ P.U) := IsAffine.of_isPullback H
  refine (isPushout_appTop_of_isPullback H).of_iso P.V.topIso P.U.topIso
    (⊤ : (Spec (.of E)).Opens).topIso
    (φ.i ⁻¹ᵁ P.U).topIso ?_ ?_ ?_ ?_
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm
  · exact (arrowResLEAppIso _ _ _ _).hom.w.symm

theorem hasSectionValueAt_genericFieldPoint (Y : Scheme.{0}) [IsIntegral Y] (W : Y.Opens)
    (h : genericPoint Y ∈ W)
    (s : Γ(Y, W)) : HasSectionValueAt (genericFieldPoint Y) s (Y.presheaf.germ W (genericPoint Y) h s) := by
  have e : genericFieldPoint Y = Spec.map (𝟙 _) ≫ Y.fromSpecStalk (genericPoint Y) := by simp [genericFieldPoint]
  unfold HasSectionValueAt
  rw [e]
  have h' : (Spec.map (𝟙 (Y.presheaf.stalk (genericPoint Y))) ≫ Y.fromSpecStalk (genericPoint Y))
      (IsLocalRing.closedPoint _) ∈ W := by simpa using h
  refine ⟨h', ?_⟩
  have := ConcreteCategory.congr_hom
    (Scheme.germ_stalkClosedPointTo_Spec_fromSpecStalk
      (𝟙 (Y.presheaf.stalk (genericPoint Y))) W h') s
  rw [CategoryTheory.comp_apply] at this
  exact this

theorem hasSectionValueAt_appLE {T : Scheme.{0}} {L : Type} [Field L] (t : Spec (.of L) ⟶ T)
    (V : T.Opens) (hV : ⊤ ≤ t ⁻¹ᵁ V) (g : Γ(T, V)) :
    HasSectionValueAt t g ((Scheme.ΓSpecIso (.of L)).hom (t.appLE V ⊤ hV g)) := by
  have h : pointImage t ∈ V := hV trivial
  refine ⟨h, ?_⟩
  have := ConcreteCategory.congr_hom (Scheme.germ_stalkClosedPointTo t V h) g
  rw [CategoryTheory.comp_apply] at this
  refine this.trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Hom.appLE, CategoryTheory.comp_apply]
  rfl

theorem algebraMap_eq_germ_appLE {F : Type} [Field F] (C : SmoothCurveData F) (W : C.X.Opens)
    (h : genericPoint C.X ∈ W) (s : Γ(Spec (.of F), ⊤)) :
    algebraMap F C.field ((Scheme.ΓSpecIso (.of F)).hom s) =
      C.X.presheaf.germ W _ h (C.hom.appLE ⊤ W le_top s) := by
  show SmoothCurveData.constants2 C.hom _ = _
  simp [SmoothCurveData.constants2, Scheme.Hom.appLE, Scheme.Hom.appTop]
  erw [TopCat.Presheaf.germ_res_apply]
  rfl

theorem closedPoint_genericFieldPoint (Y : Scheme.{0}) [IsIntegral Y] :
    pointImage (genericFieldPoint Y) = genericPoint Y :=
  Scheme.fromSpecStalk_closedPoint

theorem closedPoint_q_eq_image_generic {Φ : NodalFamily2} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E) :
    pointImage φ.q = φ.i (genericPoint φ.C.X) := by
  show φ.i (pointImage (genericFieldPoint φ.C.X)) = _
  rw [closedPoint_genericFieldPoint]

theorem top_le_preimage_of_mem {Φ : NodalFamily2} {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E) (P : Φ.AffineChartData)
    (h : pointImage φ.q ∈ P.U) : ⊤ ≤ φ.t ⁻¹ᵁ P.V := by
  intro x _
  have hx : x = φ.C.hom (genericPoint φ.C.X) := Subsingleton.elim _ _
  have hw : Φ.π (φ.i (genericPoint φ.C.X)) = φ.t (φ.C.hom (genericPoint φ.C.X)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, φ.isPullback.w]
  show φ.t x ∈ P.V
  rw [hx, ← hw]
  exact P.le (closedPoint_q_eq_image_generic φ ▸ h)

theorem hasValueAt_piece_generator (hPlaceResidue4 : PointEvaluationProperties) (hSectionLaws : SectionEvaluationProperties) {Φ : NodalFamily2}
    {E : Type} [Field E] (φ : Φ.RelativeHeightBounds E) (P : Φ.AffineChartData) (h : pointImage φ.q ∈ P.U)
    (hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U) (b : P.B) :
    HasValueAt φ.q (P.ι b) (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) := by
  have hu : pointImage (genericFieldPoint φ.C.X) ∈ φ.i ⁻¹ᵁ P.U := by
    rw [closedPoint_genericFieldPoint]; exact hg
  have hs := ((hSectionLaws φ.C.X (φ.i ⁻¹ᵁ P.U) φ.C.field).1 (genericFieldPoint φ.C.X)).2.2 Φ.X φ.i P.U
    le_rfl b
    (φ.C.X.presheaf.germ _ _ hg (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b)) hu
  exact ((hPlaceResidue4 Φ.X φ.C.field φ.q).2.1 P.U P.mem b _ h).2
    (hs.1 (hasSectionValueAt_genericFieldPoint _ _ hg _))

theorem affine_fiber_evaluation_step : AffineFiberEvaluationStep := by
  intro _ _ hPlaceResidue4 hSectionLaws _ _ Φ E _ _ φ P
  refine ⟨fun h => ?_, fun t ρ hr => ?_⟩
  · have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
      show φ.i _ ∈ P.U
      rw [← closedPoint_q_eq_image_generic]
      exact h
    have htop := top_le_preimage_of_mem φ P h
    refine ⟨(φ.t.appLE P.V ⊤ htop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom,
      (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl ≫ φ.C.X.presheaf.germ _ _ hg).hom, h, fun g => ?_,
      fun b => ?_⟩
    · exact hasSectionValueAt_appLE φ.t P.V htop g
    · exact hasValueAt_piece_generator hPlaceResidue4 hSectionLaws φ P h hg b
  obtain ⟨h, ht, hρ⟩ := hr
  have hg : genericPoint φ.C.X ∈ φ.i ⁻¹ᵁ P.U := by
    show φ.i _ ∈ P.U
    rw [← closedPoint_q_eq_image_generic]
    exact h
  have htop := top_le_preimage_of_mem φ P h
  obtain ⟨pullbackCone, hpo⟩ := pullback_piece_affine_pushout φ P htop
  let germMap := φ.C.X.presheaf.germ (φ.i ⁻¹ᵁ P.U) _ hg
  have hRhoEq : ∀ b, ρ b = germMap (φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl b) := by
    intro b
    obtain ⟨⟨ψ, hψ, -⟩, -⟩ := hPlaceResidue4 Φ.X φ.C.field φ.q
    obtain ⟨h1, e1⟩ := (hψ _ _).1 (hρ b)
    obtain ⟨h2, e2⟩ := (hψ _ _).1 (hasValueAt_piece_generator hPlaceResidue4 hSectionLaws φ P h hg b)
    exact e1.symm.trans e2
  have htEq : ∀ g, t g = (Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop g) := by
    intro g
    obtain ⟨h1, e1⟩ := ht g
    obtain ⟨h2, e2⟩ := hasSectionValueAt_appLE φ.t P.V htop g
    exact e1.symm.trans e2
  have hAlgMapEq : ∀ c : E, algebraMap E φ.C.field c =
      germMap (φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top ((Scheme.ΓSpecIso (.of E)).inv c)) := by
    intro c
    rw [← algebraMap_eq_germ_appLE φ.C _ hg]
    simp
  have hw : ∀ a, φ.i.appLE P.U (φ.i ⁻¹ᵁ P.U) le_rfl (Φ.π.appLE P.V P.U P.le a) =
      φ.C.hom.appLE ⊤ (φ.i ⁻¹ᵁ P.U) le_top (φ.t.appLE P.V ⊤ htop a) := by
    intro a
    rw [← CategoryTheory.comp_apply, ← CategoryTheory.comp_apply, hpo.w]
  have hCommSq : ρ.comp (algebraMap P.A P.B) = (algebraMap E φ.C.field).comp t := by
    refine RingHom.ext fun a => ?_
    refine (hRhoEq (Φ.π.appLE P.V P.U P.le a)).trans ((congrArg germMap (hw a)).trans ?_)
    show _ = algebraMap E φ.C.field (t a)
    rw [htEq a, hAlgMapEq]
    simp
  have hsub : ∀ x ∈ Algebra.adjoin E (Set.range ρ), x ∈ Set.range germMap := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      exact ⟨_, (hRhoEq b).symm⟩
    | algebraMap r => exact ⟨_, (hAlgMapEq r).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a * b, map_mul _ _ _⟩
  let mappedCurve := Algebra.adjoin E (Set.range ρ)
  let restrictHom : Γ(Φ.X, P.U) ⟶ CommRingCat.of mappedCurve :=
    CommRingCat.ofHom (ρ.codRestrict mappedCurve fun b => Algebra.subset_adjoin ⟨b, rfl⟩)
  let specHom : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of mappedCurve :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E mappedCurve)
  have kw : Φ.π.appLE P.V P.U P.le ≫ restrictHom = φ.t.appLE P.V ⊤ htop ≫ specHom := by
    ext a
    show ρ (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E φ.C.field ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hCommSq a).trans (congrArg (algebraMap E φ.C.field) (htEq a))
  have hGermEq : ∀ a, germMap a = ((hpo.desc restrictHom specHom kw) a : mappedCurve) := by
    have : hpo.desc restrictHom specHom kw ≫ CommRingCat.ofHom mappedCurve.val.toRingHom = germMap := by
      apply hpo.hom_ext
      · rw [hpo.inl_desc_assoc]
        ext b
        exact hRhoEq b
      · rw [hpo.inr_desc_assoc]
        ext s
        exact algebraMap_eq_germ_appLE φ.C _ hg s
    intro a
    rw [← this]
    rfl
  have hAdjoinEq : (Algebra.adjoin E (Set.range ρ) : Set φ.C.field) = regularFunctions (φ.i ⁻¹ᵁ P.U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, rfl⟩ := hsub x hx
      exact ⟨hg, a, rfl⟩
    · rintro ⟨h', a, rfl⟩
      show germMap a ∈ _
      rw [hGermEq a]
      exact ((hpo.desc restrictHom specHom kw) a).2
  have hAdjoinTop : IntermediateField.adjoin E (Set.range ρ) = ⊤ := by
    have : Nonempty (φ.i ⁻¹ᵁ P.U) := ⟨⟨_, hg⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen φ.C.X _ pullbackCone
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := Γ(φ.C.X, φ.i ⁻¹ᵁ P.U)) x
    have mem : ∀ c : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U),
        algebraMap _ φ.C.field c ∈ IntermediateField.adjoin E (Set.range ρ) := by
      intro c
      apply IntermediateField.algebra_adjoin_le_adjoin
      show germMap c ∈ _
      rw [hGermEq c]
      exact ((hpo.desc restrictHom specHom kw) c).2
    exact div_mem (mem a) (mem b)
  refine ⟨⟨hCommSq, hAdjoinTop⟩, pullbackCone, hAdjoinEq, fun R _ _ ν hν => ?_⟩
  let nuHom : Γ(Φ.X, P.U) ⟶ CommRingCat.of R := CommRingCat.ofHom ν
  let globalSectionMap : Γ(Spec (.of E), ⊤) ⟶ CommRingCat.of R :=
    (Scheme.ΓSpecIso (.of E)).hom ≫ CommRingCat.ofHom (algebraMap E R)
  have hSqComm : Φ.π.appLE P.V P.U P.le ≫ nuHom = φ.t.appLE P.V ⊤ htop ≫ globalSectionMap := by
    ext a
    show ν (Φ.π.appLE P.V P.U P.le a) =
      algebraMap E R ((Scheme.ΓSpecIso (.of E)).hom (φ.t.appLE P.V ⊤ htop a))
    exact (DFunLike.congr_fun hν a).trans (congrArg (algebraMap E R) (htEq a))
  let d := hpo.desc nuHom globalSectionMap hSqComm
  have hinj : Function.Injective germMap := germ_injective_of_isIntegral _ _ hg
  let e : Γ(φ.C.X, φ.i ⁻¹ᵁ P.U) ≃+* germMap.hom.range := RingEquiv.ofBijective germMap.hom.rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), germMap.hom.rangeRestrict_surjective⟩
  let incl : mappedCurve →+* germMap.hom.range :=
    mappedCurve.val.toRingHom.codRestrict _ fun w => RingHom.mem_range.2 (hsub w.1 w.2)
  let toR2 : mappedCurve →+* R := d.hom.comp (e.symm.toRingHom.comp incl)
  have he : ∀ a (w : mappedCurve), germMap a = w → e.symm (incl w) = a := by
    intro a w haw
    rw [RingEquiv.symm_apply_eq]
    apply Subtype.ext
    exact haw.symm
  refine ⟨{ toR2 with commutes' := fun c => ?_ }, fun a => ?_⟩
  · show d (e.symm (incl (algebraMap E mappedCurve c))) = algebraMap E R c
    rw [he _ (algebraMap E mappedCurve c) (hAlgMapEq c).symm]
    have := congrArg (fun m => m.hom ((Scheme.ΓSpecIso (.of E)).inv c)) (hpo.inr_desc nuHom globalSectionMap hSqComm)
    exact this.trans (by simp [globalSectionMap])
  · show d (e.symm (incl ⟨ρ a, _⟩)) = ν a
    rw [he _ ⟨ρ a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ (hRhoEq a).symm]
    have := congrArg (fun m => m.hom a) (hpo.inl_desc nuHom globalSectionMap hSqComm)
    exact this

end ArithmeticCore.SmoothCurveData.WeightedCopyFamily
