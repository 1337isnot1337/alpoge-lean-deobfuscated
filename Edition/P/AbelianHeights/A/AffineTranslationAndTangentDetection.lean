/- Reading edition
Uses affine tensor products to show that translation preserves vanishing section
derivatives and derives detection of tangent directions by local sections on abelian
varieties.
-/

module

public import P.AbelianHeights.S.SectionsSeparatingTangentDirections

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open CategoryTheory AlgebraicGeometry Filter Topology TensorProduct CartesianMonoidalCategory
  MonObj GrpObj

open AbelianVariety2 (sectionValue2 specOver2)

variable {Y : Scheme.{0}}

private def sectionEvalHom (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V) : Γ(Y, V) →+* ℂ :=
  (p.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

private lemma section_value_eq_residue_map (p : Spec (.of ℂ) ⟶ Y) (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ V)
    (s : Γ(Y, V)) : sectionValue2 p V s = sectionEvalHom p V h s := by
  simp only [AbelianVariety2.sectionValue2, h, ↓reduceDIte, sectionEvalHom, CommRingCat.hom_comp,
    RingHom.comp_apply]

private lemma section_value_restrict (p : Spec (.of ℂ) ⟶ Y) {V V' : Y.Opens} (hle : V' ≤ V)
    (h : ⊤ ≤ p ⁻¹ᵁ V') (s : Γ(Y, V)) :
    sectionValue2 p V' (Y.presheaf.map (homOfLE hle).op s) = sectionValue2 p V s := by
  have h' : ⊤ ≤ p ⁻¹ᵁ V := h.trans (p.preimage_mono hle)
  rw [section_value_eq_residue_map p V' h, section_value_eq_residue_map p V h', sectionEvalHom, sectionEvalHom,
    ← Scheme.Hom.map_appLE p h (homOfLE hle).op]
  rfl

private lemma section_value_pullback {Y' : Scheme.{0}} (p : Spec (.of ℂ) ⟶ Y') (f : Y' ⟶ Y)
    (V : Y.Opens) (h : ⊤ ≤ p ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y, V)) :
    sectionValue2 p (f ⁻¹ᵁ V) (f.app V s) = sectionValue2 (p ≫ f) V s := by
  rw [section_value_eq_residue_map p (f ⁻¹ᵁ V) h, section_value_eq_residue_map (p ≫ f) V h]
  exact (congrArg (fun g => (g ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom s)
    (Scheme.Hom.comp_appLE p f V ⊤ h)).symm

private lemma section_value_spec_map2 {R : CommRingCat.{0}} (φ : R ⟶ .of ℂ) (x : Γ(Spec R, ⊤)) :
    sectionValue2 (Spec.map φ) ⊤ x = φ ((Scheme.ΓSpecIso R).hom x) := by
  have h : ⊤ ≤ Spec.map φ ⁻¹ᵁ (⊤ : (Spec R).Opens) := le_rfl
  rw [section_value_eq_residue_map _ _ h, sectionEvalHom]
  change ((Spec.map φ).appLE ⊤ (Spec.map φ ⁻¹ᵁ ⊤) le_rfl ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom x = _
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (fun g => g.hom x) (Scheme.ΓSpecIso_naturality φ)

private lemma mem_basic_open_iff_value_ne_zero (p : Spec (.of ℂ) ⟶ Y) {V : Y.Opens}
    (h : ⊤ ≤ p ⁻¹ᵁ V) (r : Γ(Y, V)) : ⊤ ≤ p ⁻¹ᵁ Y.basicOpen r ↔ sectionValue2 p V r ≠ 0 := by
  have e : p ⁻¹ᵁ Y.basicOpen r = (Spec (.of ℂ)).basicOpen (p.appLE V ⊤ h r) := by
    rw [Scheme.basicOpen_appLE, top_inf_eq]
  rw [e, section_value_eq_residue_map p V h, sectionEvalHom, CommRingCat.hom_comp, RingHom.comp_apply]
  constructor
  · intro hx h0
    have hz : p.appLE V ⊤ h r = 0 := by
      apply (Scheme.ΓSpecIso (.of ℂ)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact h0
    rw [hz, Scheme.basicOpen_zero] at hx
    exact (hx (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)).elim
  · intro h0
    have hu : IsUnit (p.appLE V ⊤ h r) := by
      have : IsUnit ((Scheme.ΓSpecIso (.of ℂ)).inv ((Scheme.ΓSpecIso (.of ℂ)).hom
          (p.appLE V ⊤ h r))) := (isUnit_iff_ne_zero.mpr h0).map _
      simpa using this
    rw [Scheme.basicOpen_of_isUnit _ hu]

private lemma spec_map_section_eval_comp_from_spec (p : Spec (.of ℂ) ⟶ Y) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : ⊤ ≤ p ⁻¹ᵁ W) : Spec.map (CommRingCat.ofHom (sectionEvalHom p W h)) ≫ hW.fromSpec = p := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec p hW (isAffineOpen_top _) h
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e
  rw [sectionEvalHom, CommRingCat.ofHom_hom, Spec.map_comp, Category.assoc, e, ← Category.assoc,
    ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

variable {F : Type} [Field F]

private def chartBaseMap2 (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    CommRingCat.of F ⟶ Γ(A.toOver.left, W) :=
  Spec.preimage (hW.fromSpec ≫ A.toOver.hom)

private def AffineCoordinateRing (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (_ : IsAffineOpen W) :
    Type :=
  Γ(A.toOver.left, W)

private instance chartCommRing (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : CommRing (AffineCoordinateRing A hW) :=
  inferInstanceAs (CommRing Γ(A.toOver.left, W))

private instance chartAlgebra2 (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Algebra F (AffineCoordinateRing A hW) :=
  (chartBaseMap2 A hW).hom.toAlgebra

private def affineChartMorphism (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    Spec (.of (AffineCoordinateRing A hW)) ⟶ A.toOver.left :=
  hW.fromSpec

private lemma chart_comp_structure_map (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    affineChartMorphism A hW ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom (algebraMap F (AffineCoordinateRing A hW))) :=
  (Spec.map_preimage (hW.fromSpec ≫ A.toOver.hom)).symm

private def affinePointEval (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    AffineCoordinateRing A hW →+* ℂ :=
  sectionEvalHom p.left W h

private lemma spec_eval_comp_chart (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (affinePointEval A hW p h)) ≫ affineChartMorphism A hW = p.left :=
  spec_map_section_eval_comp_from_spec p.left hW h

private lemma chart_eval_comp_algebraMap (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    (affinePointEval A hW p h).comp (algebraMap F (AffineCoordinateRing A hW)) = emb := by
  have e : Spec.map (CommRingCat.ofHom ((affinePointEval A hW p h).comp (algebraMap F (AffineCoordinateRing A hW)))) =
      Spec.map (CommRingCat.ofHom emb) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp, ← chart_comp_structure_map, ← Category.assoc,
      spec_eval_comp_chart, Over.w p]
    rfl
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective e)

private abbrev chartProduct (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) : Over (Spec (.of F)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW))))

private lemma left_chart_comp_structure_map (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
      AffineCoordinateRing A hW →+* AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW)) ≫ affineChartMorphism A hW) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW))) := by
  rw [Category.assoc, chart_comp_structure_map, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private lemma right_chart_comp_structure_map (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) :
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      AffineCoordinateRing A hW →ₐ[F] AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW).toRingHom) ≫ affineChartMorphism A hW) ≫
      A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW))) := by
  rw [Category.assoc, chart_comp_structure_map, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext fun x => Algebra.TensorProduct.includeRight.commutes x

private def leftChartProjection (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    chartProduct A hW ⟶ A.toOver :=
  Over.homMk _ (left_chart_comp_structure_map A hW)

private def rightChartProjection (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    chartProduct A hW ⟶ A.toOver :=
  Over.homMk _ (right_chart_comp_structure_map A hW)

private def chartDifference (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W) :
    chartProduct A hW ⟶ A.toOver :=
  lift (rightChartProjection A hW) (leftChartProjection A hW ≫ ι) ≫ μ

private def chartEvalAlgHom (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (h : ⊤ ≤ p.left ⁻¹ᵁ W) :
    letI := emb.toAlgebra
    AffineCoordinateRing A hW →ₐ[F] ℂ :=
  letI := emb.toAlgebra
  { affinePointEval A hW p h with
    commutes' := fun c => RingHom.congr_fun (chart_eval_comp_algebraMap A hW p h) c }

private def chartProductEval (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW →+* ℂ :=
  letI := emb.toAlgebra
  (Algebra.TensorProduct.productMap (chartEvalAlgHom A hW p hp) (chartEvalAlgHom A hW q hq)).toRingHom

private lemma chart_product_eval_tmul (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) (a c : AffineCoordinateRing A hW) :
    chartProductEval A hW p hp q hq (a ⊗ₜ c) = affinePointEval A hW p hp a * affinePointEval A hW q hq c :=
  rfl

private lemma product_eval_comp_algebraMap (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    (chartProductEval A hW p hp q hq).comp (algebraMap F (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW)) = emb := by
  let := emb.toAlgebra
  exact RingHom.ext fun x =>
    (Algebra.TensorProduct.productMap (chartEvalAlgHom A hW p hp) (chartEvalAlgHom A hW q hq)).commutes x

private lemma spec_product_eval_over_base (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    Spec.map (CommRingCat.ofHom (chartProductEval A hW p hp q hq)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap F (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW))) =
      Spec.map (CommRingCat.ofHom emb) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, product_eval_comp_algebraMap]

private def chartPointPair (A : AbelianVariety2 F) {W : A.toOver.left.Opens} (hW : IsAffineOpen W)
    {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) : specOver2 emb ⟶ chartProduct A hW :=
  Over.homMk (Spec.map (CommRingCat.ofHom (chartProductEval A hW p hp q hq))) (spec_product_eval_over_base A hW p hp q hq)

private lemma chart_point_pair_left (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    chartPointPair A hW p hp q hq ≫ leftChartProjection A hW = p := by
  have e : (chartProductEval A hW p hp q hq).comp Algebra.TensorProduct.includeLeftRingHom =
      affinePointEval A hW p hp := by
    ext a
    simp [chartProductEval, chartEvalAlgHom]
  ext1
  change Spec.map (CommRingCat.ofHom (chartProductEval A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫ affineChartMorphism A hW) = p.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, spec_eval_comp_chart]

private lemma chart_point_pair_right (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (p : specOver2 emb ⟶ A.toOver) (hp : ⊤ ≤ p.left ⁻¹ᵁ W)
    (q : specOver2 emb ⟶ A.toOver) (hq : ⊤ ≤ q.left ⁻¹ᵁ W) :
    chartPointPair A hW p hp q hq ≫ rightChartProjection A hW = q := by
  have e : (chartProductEval A hW p hp q hq).comp (Algebra.TensorProduct.includeRight :
      AffineCoordinateRing A hW →ₐ[F] AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW).toRingHom = affinePointEval A hW q hq := by
    ext c
    simp [chartProductEval, chartEvalAlgHom]
  ext1
  change Spec.map (CommRingCat.ofHom (chartProductEval A hW p hp q hq)) ≫
    (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      AffineCoordinateRing A hW →ₐ[F] AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW).toRingHom) ≫ affineChartMorphism A hW) = q.left
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e, spec_eval_comp_chart]

private lemma chart_point_pair_difference (A : AbelianVariety2 F) {W : A.toOver.left.Opens}
    (hW : IsAffineOpen W) {emb : F →+* ℂ} (P Q : A.points2 emb)
    (hp : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W) (hq : ⊤ ≤ (Additive.toMul Q).left ⁻¹ᵁ W) :
    chartPointPair A hW _ hp _ hq ≫ chartDifference A hW = Additive.toMul (Q - P) := by
  rw [chartDifference, ← Category.assoc, comp_lift, chart_point_pair_right, ← Category.assoc,
    chart_point_pair_left]
  rfl

private lemma translated_section_deriv_eq_zero (A : AbelianVariety2 F) {emb : F →+* ℂ}
    {W : A.toOver.left.Opens} (hW : IsAffineOpen W) (P : A.points2 emb) (pathPoint : ℂ → A.points2 emb)
    (hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W)
    (hEventuallyCover : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (pathPoint x)).left ⁻¹ᵁ W)
    (hDerivZero10 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue2 (Additive.toMul (pathPoint x)).left W c) 0 0)
    {U : A.toOver.left.Opens} (s : Γ(A.toOver.left, U))
    (hU : ⊤ ≤ (Additive.toMul (pathPoint 0 - P)).left ⁻¹ᵁ U) :
    HasDerivAt (fun x => sectionValue2 (Additive.toMul (pathPoint x - P)).left U s) 0 0 := by
  classical
  let Φ : AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW → ℂ → ℂ := fun y x =>
    if hq : ⊤ ≤ (Additive.toMul (pathPoint x)).left ⁻¹ᵁ W then
      chartProductEval A hW (Additive.toMul P) hP (Additive.toMul (pathPoint x)) hq y else 0
  have hΦ : ∀ y, HasDerivAt (Φ y) 0 0 := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul a c =>
      have e : Φ (a ⊗ₜ c) =ᶠ[𝓝 0] fun x => affinePointEval A hW (Additive.toMul P) hP a *
          sectionValue2 (Additive.toMul (pathPoint x)).left W c := by
        filter_upwards [hEventuallyCover] with x hx
        simp only [Φ, hx, ↓reduceDIte, chart_product_eval_tmul]
        congr 1
        exact (section_value_eq_residue_map _ W hx c).symm
      simpa using
        ((hDerivZero10 c).const_mul (affinePointEval A hW (Additive.toMul P) hP a)).congr_of_eventuallyEq e
    | add y z hy hz =>
      have e : Φ (y + z) =ᶠ[𝓝 0] fun x => Φ y x + Φ z x := by
        filter_upwards [hEventuallyCover] with x hx
        simp only [Φ, hx, ↓reduceDIte, map_add]
      simpa using (hy.add hz).congr_of_eventuallyEq e
  have hPreimageTop : ⊤ ≤ (Additive.toMul (pathPoint 0)).left ⁻¹ᵁ W := hEventuallyCover.self_of_nhds
  have hChart := chart_point_pair_difference A hW P (pathPoint 0) hP hPreimageTop
  have hBaseMem : (chartPointPair A hW _ hP _ hPreimageTop).left.base (default : Spec (.of ℂ)) ∈
      (chartDifference A hW).left ⁻¹ᵁ U := by
    have := hU (show (default : Spec (.of ℂ)) ∈ (⊤ : (Spec (.of ℂ)).Opens) from trivial)
    rw [← hChart] at this
    exact this
  obtain ⟨r, hBasicOpen, hr0⟩ := (isAffineOpen_top (Spec (.of (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW))))
    |>.exists_basicOpen_le (V := (chartDifference A hW).left ⁻¹ᵁ U) ⟨_, hBaseMem⟩ trivial
  have hPreimageAll : ∀ x (hq : ⊤ ≤ (Additive.toMul (pathPoint x)).left ⁻¹ᵁ W)
      (y : Γ(Spec (.of (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW)), ⊤)),
      sectionValue2 (chartPointPair A hW _ hP _ hq).left ⊤ y =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
    intro x hq y
    change sectionValue2 (Spec.map (CommRingCat.ofHom _)) ⊤ y = _
    rw [section_value_spec_map2]
    simp only [Φ, hq, ↓reduceDIte]
    rfl
  have hmem : ∀ x (hq : ⊤ ≤ (Additive.toMul (pathPoint x)).left ⁻¹ᵁ W),
      (⊤ ≤ (chartPointPair A hW _ hP _ hq).left ⁻¹ᵁ (Spec _).basicOpen r ↔
        Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0) := by
    intro x hq
    refine (mem_basic_open_iff_value_ne_zero (V := ⊤) (chartPointPair A hW _ hP _ hq).left
      (fun _ _ => trivial) r).trans ?_
    rw [hPreimageAll x hq]
  have h0 : Φ ((Scheme.ΓSpecIso _).hom r) 0 ≠ 0 := (hmem 0 hPreimageTop).mp fun y _ => by
    rw [Subsingleton.elim (α := Spec (.of ℂ)) y default]
    exact hr0
  have hEventuallyNe : ∀ᶠ x in 𝓝 (0 : ℂ), Φ ((Scheme.ΓSpecIso _).hom r) x ≠ 0 :=
    (hΦ _).continuousAt.eventually_ne h0
  obtain ⟨⟨b, m⟩, hb⟩ := IsLocalization.mk'_surjective (Submonoid.powers r)
    ((Spec _).presheaf.map (homOfLE hBasicOpen).op ((chartDifference A hW).left.app U s))
  obtain ⟨n, hn⟩ := Submonoid.mem_powers_iff _ _ |>.mp m.2
  have key := IsLocalization.mk'_spec (Γ(Spec (.of (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW)),
    (Spec _).basicOpen r)) b m
  dsimp only at hb
  rw [hb, ← hn, map_pow] at key
  have e : (fun x => sectionValue2 (Additive.toMul (pathPoint x - P)).left U s) =ᶠ[𝓝 0]
      fun x => Φ ((Scheme.ΓSpecIso _).hom b) x / Φ ((Scheme.ΓSpecIso _).hom r) x ^ n := by
    filter_upwards [hEventuallyCover, hEventuallyNe] with x hq hx
    have hm := (hmem x hq).mpr hx
    have hd := chart_point_pair_difference A hW P (pathPoint x) hP hq
    have halg : ∀ y, sectionValue2 (chartPointPair A hW _ hP _ hq).left ((Spec _).basicOpen r)
        (algebraMap Γ(Spec (.of (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW)), ⊤)
          Γ(Spec (.of (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW)),
            (Spec (.of (AffineCoordinateRing A hW ⊗[F] AffineCoordinateRing A hW))).basicOpen r) y) =
        Φ ((Scheme.ΓSpecIso _).hom y) x := by
      intro y
      rw [← hPreimageAll x hq y]
      exact section_value_restrict _ (Scheme.basicOpen_le _ r) hm y
    have hs : sectionValue2 (chartPointPair A hW _ hP _ hq).left ((Spec _).basicOpen r)
        ((Spec _).presheaf.map (homOfLE hBasicOpen).op ((chartDifference A hW).left.app U s)) =
        sectionValue2 (Additive.toMul (pathPoint x - P)).left U s := by
      rw [section_value_restrict _ hBasicOpen hm,
        section_value_pullback _ _ _ (hm.trans (Scheme.Hom.preimage_mono _ hBasicOpen)), ← hd]
      rfl
    have v := congrArg (sectionEvalHom (chartPointPair A hW _ hP _ hq).left _ hm) key
    rw [map_mul, map_pow] at v
    simp only [← section_value_eq_residue_map _ _ hm] at v
    rw [halg, halg, hs] at v
    rw [eq_div_iff (pow_ne_zero _ hx)]
    exact v
  have hq' : HasDerivAt (fun x => Φ ((Scheme.ΓSpecIso _).hom b) x /
      Φ ((Scheme.ΓSpecIso _).hom r) x ^ n) 0 0 := by
    convert (hΦ _).div ((hΦ _).pow n) (pow_ne_zero n h0) using 1
    simp
  exact hq'.congr_of_eventuallyEq e

theorem exists_section_detecting_tangent : sectionsSeparateTangents := by
  intro F _ A emb U t u N M hM hMN hN W _ hW z₀ hz₀ v hvNe
  by_contra hcon
  push Not at hcon
  let v' : Fin A.dim → ℂ := N.mulVec ((M : ℂ)⁻¹ • v)
  let P : A.points2 emb := A.scaledMatrixUniformization u N M z₀
  let pathPoint : ℂ → A.points2 emb := fun x => A.scaledMatrixUniformization u N M (z₀ + x • v)
  have hSubPoint : ∀ x, pathPoint x - P = u (x • v') := by
    intro x
    change u _ - u _ = u _
    rw [smul_add, Matrix.mulVec_add, map_add, add_sub_cancel_left, smul_comm,
      Matrix.mulVec_smul]
  have hP : ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ W := hz₀.self_of_nhds
  have hEventuallyCover : ∀ᶠ x in 𝓝 (0 : ℂ), ⊤ ≤ (Additive.toMul (pathPoint x)).left ⁻¹ᵁ W := by
    have hl : Tendsto (fun x : ℂ => z₀ + x • v) (𝓝 0) (𝓝 z₀) := by
      have : Continuous (fun x : ℂ => z₀ + x • v) := by fun_prop
      simpa using this.tendsto 0
    exact hl.eventually hz₀
  let L : (Fin A.dim → ℂ) →L[ℂ] (Fin A.dim → ℂ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' N ∘ₗ ((M : ℂ)⁻¹ • LinearMap.id))
  have hL : ∀ z, L z = N.mulVec ((M : ℂ)⁻¹ • z) := fun z => by
    simp [L, Matrix.toLin'_apply, Matrix.mulVec_smul]
  have hDerivZero10 : ∀ c : Γ(A.toOver.left, W),
      HasDerivAt (fun x => sectionValue2 (Additive.toMul (pathPoint x)).left W c) 0 0 := by
    intro c
    obtain ⟨hopen, hdiff⟩ := hMN.isOpenPreimage W c
    have hLMem : L z₀ ∈ {z | ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ W} := by
      change ⊤ ≤ (Additive.toMul (u (L z₀))).left ⁻¹ᵁ W
      rw [hL]
      exact hP
    have hDiffComp := (hdiff.differentiableAt (hopen.mem_nhds hLMem)).comp z₀ L.differentiableAt
    have hFunEq : (fun z => sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W c) =
        (fun z => sectionValue2 (Additive.toMul (u z)).left W c) ∘ L := by
      funext z
      simp only [Function.comp, hL]
      rfl
    have hg : HasFDerivAt (fun z => sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W c)
        (fderiv ℂ (fun z => sectionValue2 (Additive.toMul (A.scaledMatrixUniformization u N M z)).left W c) z₀)
        z₀ := by
      rw [hFunEq]
      exact hDiffComp.hasFDerivAt
    have hLineDeriv : HasDerivAt (fun x : ℂ => z₀ + x • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z₀
    have := hg.comp_hasDerivAt_of_eq (0 : ℂ) hLineDeriv (by simp)
    rw [hcon c] at this
    exact this
  have hSubPreimage : ⊤ ≤ (Additive.toMul (pathPoint 0 - P)).left ⁻¹ᵁ U := by
    rw [hSubPoint, zero_smul]
    exact hMN.zero_mem
  have hi : ∀ i,
      HasDerivAt (fun x : ℂ => sectionValue2 (Additive.toMul (u (x • v'))).left U (t i)) 0 0 := by
    intro i
    have := translated_section_deriv_eq_zero A hW P pathPoint hP hEventuallyCover hDerivZero10 (t i) hSubPreimage
    simpa only [hSubPoint] using this
  have hs : HasDerivAt (fun x : ℂ => x • v') v' 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const v'
  have hT := hMN.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hs (by simp)
  have hvZero : v' = 0 := by
    funext i
    simpa using (hasDerivAt_pi.mp hT i).unique (hi i)
  have hScaledNe : (M : ℂ)⁻¹ • v ≠ 0 := smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr hM.ne')) hvNe
  exact hN (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hScaledNe, hvZero⟩)

end ArithmeticCore.AbelianHeights2
