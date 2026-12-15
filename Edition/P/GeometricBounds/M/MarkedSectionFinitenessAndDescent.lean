/- Reading edition
Establishes coordinate determination and good reduction criteria for marked forms, then
proves finiteness of section targets and their descent under a splitting hypothesis.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.F.FiltrationUniquenessFromBoxCoefficients

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2

open ArithmeticCore.MilnorWood2.Genus2 (SaturatedFiltration small)

variable {g n : ℕ}

private theorem coordinate_map3 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (M : PointedFiltration R g n) :
    (M.map ρ).coordinate9 = ρ ∘ M.coordinate9 := by
  funext p
  rcases p with ⟨j, w⟩ | ⟨i, j⟩ <;> rfl

private theorem marked_model_ext {R : Type} [CommRing R] {M M' : PointedFiltration R g n} (h₁ : M.toSaturatedFiltration = M'.toSaturatedFiltration)
    (h₂ : M.val = M'.val) : M = M' := by
  obtain ⟨C, v⟩ := M
  obtain ⟨C', v'⟩ := M'
  cases h₁
  cases h₂
  rfl

private theorem aeval_comp_ringHom2 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem value_map6 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    (p : ℕ → R) (y : R⸨X⸩) : nonpositiveCoeffPairing (ρ ∘ p) (y.map ρ) = ρ (nonpositiveCoeffPairing p y) := by
  unfold nonpositiveCoeffPairing
  refine (finsum_congr fun l => ?_).trans (ρ.toAddMonoidHom.map_finsum_of_injective hρ _).symm
  simp [HahnSeries.map_coeff]

private theorem isPoint_of_map_injective {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C : SaturatedFiltration R g} {p : ℕ → R} (h : IsPoint2 (C.map ρ) (ρ ∘ p)) : IsPoint2 C p := by
  obtain ⟨h0, hZeroMap, hmul⟩ := h
  refine ⟨hρ (by rw [map_one]; exact h0), fun j hj => hρ (by rw [map_zero]; exact hZeroMap j hj), fun a b => hρ ?_⟩
  have hm : (C.f a * C.f b).map ρ = (C.map ρ).f a * (C.map ρ).f b := HahnSeries.map_mul (ρ : R →ₙ+* R')
  rw [map_mul, ← value_map6 hρ, hm]
  exact hmul a b

private theorem forall_coordinate_box_of_range {N : ℕ} {co : Fin N → PointedFiltrationCoord n} (h : Set.range co = coordinateBox g n)
    {P : PointedFiltrationCoord n → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ coordinateBox g n, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem inl_mem_coordinate_box {p : ℕ × ℤ} (hp : p ∈ Genus2.coordinateBox g) : (Sum.inl p : PointedFiltrationCoord n) ∈ coordinateBox g n :=
  Finset.inl_mem_disjSum.2 hp

private theorem inr_mem_coordinate_box (i : Fin n) {j : ℕ} (hj : j ∈ Set.Icc 1 (4 * g + 1)) :
    (Sum.inr (i, j) : PointedFiltrationCoord n) ∈ coordinateBox g n :=
  Finset.inr_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 hj⟩)

private theorem detects_one_iff_nonzero_every_fiber {R : Type} [CommRing R] {M : PointedFiltration R g n} {ι : Type} {δ : ι → R}
    (h : M.DetectsGeometricGoodReduction δ) : (M.DetectsGeometricGoodReduction fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem detects_one_iff_exists_ne_zero {L : Type} [Field L] {M : PointedFiltration L g n} {ι : Type} {δ : ι → L}
    (h : M.DetectsGeometricGoodReduction δ) : (M.DetectsGeometricGoodReduction fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [detects_one_iff_nonzero_every_fiber h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem detects_one_iff_exists_unit {O : Type} [CommRing O] [IsLocalRing O] {M : PointedFiltration O g n} {ι : Type}
    {δ : ι → O} (h : M.DetectsGeometricGoodReduction δ) : (M.DetectsGeometricGoodReduction fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [detects_one_iff_nonzero_every_fiber h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure (ResidueField O))
      ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O))
    refine ⟨l, ?_⟩
    by_contra hu
    apply hl
    rw [RingHom.comp_apply, (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hu), map_zero]
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (hl.map ρ).ne_zero⟩

private theorem marked_ext_of_coordinate_box (cells : Genus2.LaurentFiltrations.CellDecomposition) (pointEval2 : PointEvaluationProperties2) (hg : 0 < g) {L : Type} [Field L]
    [CharZero L] {M M' : PointedFiltration L g n} (hM : M.IsStandard) (hM' : M'.IsStandard) (hN : M.MatchedGenerated) (hN' : M'.MatchedGenerated)
    (hCornerEq3 : M.order_nonpos_and_gap_encard_eq = M'.order_nonpos_and_gap_encard_eq) (hCoeffAgree : ∀ p ∈ coordinateBox g n, M.coordinate9 p = M'.coordinate9 p) : M = M' := by
  have hc : M.toSaturatedFiltration = M'.toSaturatedFiltration :=
    Genus2.Scheme2.PoleOrderUniqueness.filtration_eq_of_box_coeffs_eq cells.order_zero_constant_coeff.hReduce cells.order_zero_constant_coeff.relation hg hM.1 hM'.1 hN hN'
      hCornerEq3 fun p hp => hCoeffAgree (Sum.inl p) (inl_mem_coordinate_box hp)
  refine marked_model_ext hc (funext fun i => ?_)
  obtain ⟨-, hMetric⟩ := pointEval2 L g M.toSaturatedFiltration hM.1
  have hp' : IsPoint2 M.toSaturatedFiltration (M'.val i) := by rw [hc]; exact hM'.2 i
  exact ((hMetric (M.val i) (hM.2 i)).2.2.1 (M'.val i) hp' fun j hj =>
    (hCoeffAgree (Sum.inr (i, j)) (inr_mem_coordinate_box i hj)).symm).symm

private theorem map_map2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : SaturatedFiltration R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show SaturatedFiltration.mk _ _ = SaturatedFiltration.mk _ _
  congr 1

private theorem map_injective4 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : SaturatedFiltration R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨frobFiltration, hFrobFilt⟩ := C
  obtain ⟨signedDivisors, dirDeriv⟩ := D
  have hS : frobFiltration = signedDivisors := congrArg SaturatedFiltration.order_nonpos_and_gap_encard_eq h
  have hf : hFrobFilt = dirDeriv := by
    funext j
    ext n
    exact hρ (congrArg (fun E : SaturatedFiltration R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem step_map2 (cells : Genus2.LaurentFiltrations.CellDecomposition) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (hg : 0 < g) {C : SaturatedFiltration R g} (hs : IsUnit (small g : R)) (hC : C.IsStandard) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : SaturatedFiltration R g} (h : C.IsGlobalSection S b D) : (C.map ρ).IsGlobalSection S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, hMapEq12, -⟩ := cells.order_zero_constant_coeff.hReduce R g D hst.2.1
  refine ⟨((cells.hSeriesAux2 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (hMapEq12 R' ρ).2.2.1 hN, ?_⟩
  rw [(hMapEq12 R' ρ).2.1]
  exact hj.map ρ

private theorem finite_filtration_section_targets (cells : Genus2.LaurentFiltrations.CellDecomposition) {L : Type} [Field L] (hg : 0 < g)
    (hs : IsUnit (small g : L)) {C : SaturatedFiltration L g} (hC : C.IsStandard) : {D : SaturatedFiltration L g | ∃ S b, C.IsGlobalSection S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.hExtensionData L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', hSurj⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => map_injective4 (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := step_map2 cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [map_map2]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := hSurj.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem finite_marked_section_targets (cells : Genus2.LaurentFiltrations.CellDecomposition) (pointEval2 : PointEvaluationProperties2) {L : Type} [Field L]
    (hg : 0 < g) (hs : IsUnit (small g : L)) {M : PointedFiltration L g n} (hM : M.IsStandard) :
    {D : PointedFiltration L g n | ∃ S b, M.IsGlobalSection S b D}.Finite := by
  refine Set.Finite.of_finite_image (f := PointedFiltration.toSaturatedFiltration) ((finite_filtration_section_targets cells hg hs hM.1).subset ?_) ?_
  · rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
    exact ⟨S, b, hD.1⟩
  · rintro D₁ ⟨S₁, b₁, h₁⟩ D₂ ⟨S₂, b₂, h₂⟩ hc
    obtain ⟨Φ₁, hΦ₁, -⟩ := h₁.2.2
    obtain ⟨Φ₂, hΦ₂, -⟩ := h₂.2.2
    have hFiltration : M.toSaturatedFiltration.EquivariantBasisChanges D₁.toSaturatedFiltration 1 Φ₂ := by rw [hc]; exact hΦ₂.1
    have hΦ : Φ₁ = Φ₂ := (cells.hNormalFormData L g M.toSaturatedFiltration 1 hM.1).1 D₁.toSaturatedFiltration Φ₁ Φ₂ hg hs.ne_zero hΦ₁.1 hFiltration
    subst hΦ
    refine marked_model_ext hc (funext fun i => ?_)
    obtain ⟨-, hMetric⟩ := pointEval2 L g M.toSaturatedFiltration hM.1
    have hp₂ : IsPoint2 D₁.toSaturatedFiltration (D₂.val i) := by rw [hc]; exact h₂.2.1.2 i
    exact ((hMetric (M.val i) (hM.2 i)).2.2.2.2.2 D₁.toSaturatedFiltration 1 Φ₁ h₁.2.1.1 hΦ₁.1).1.unique
      ⟨h₁.2.1.2 i, hΦ₁.2 i⟩ ⟨hp₂, hΦ₂.2 i⟩

private theorem marked_section_descends_of_split (cells : Genus2.LaurentFiltrations.CellDecomposition) (pointEval2 : PointEvaluationProperties2) (hStructure4 : MarkedBasisChangeProperties)
    {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → PointedFiltrationCoord n} {cell : Fin Q.r → Finset ℕ} (hg : 0 < g)
    (hD : MarkedSystemPresentation g n S₀ Q co cell) {L : Type} [Field L] [CharZero L] {M : PointedFiltration L g n} (hM : M.IsForm2 S₀)
    (hQSpec39 : Q.IsSplitAlong (M.coordinate9 ∘ co)) {L' : Type} [Field L'] (ρ : L →+* L') {S : Finset ℕ} {b : Fin (2 * g) → L'}
    {D : PointedFiltration L' g n} (h : (M.map ρ).IsGlobalSection S b D) :
    ∃ D' : PointedFiltration L g n, (∃ S' b', M.IsGlobalSection S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, hReduce2, -⟩ := cells.order_zero_constant_coeff.hReduce L g M.toSaturatedFiltration hM.1.1
  have hMapProp : (M.map ρ).IsForm2 S₀ :=
    ⟨⟨(hReduce2 L' ρ).1, fun j w hw => by show ρ (M.c j w) = 0; rw [hM.1.2.1 j w hw, map_zero],
      (hReduce2 L' ρ).2.2.1 hM.1.2.2.1, hM.1.2.2.2⟩, ((hStructure4 L g n M hg hM.2).2.2.2.2.2.2 L' ρ).1⟩
  have hDValid2 : D.IsStandard := h.2.1
  have hDEq : D.order_nonpos_and_gap_encard_eq = S := h.1.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨hDEq ▸ hDValid2.1.card, fun i hi => hDValid2.1.range i (hDEq ▸ hi)⟩
  have hz : (S', D.coordinate9 ∘ co) ∈ Q.forms2 ((M.map ρ).coordinate9 ∘ co) :=
    (hD.forms2 L' (M.map ρ) hMapProp (S', D.coordinate9 ∘ co)).2
      ⟨b, D, show (M.map ρ).IsGlobalSection (cell S') b D by rw [hS']; exact h, rfl⟩
  rw [coordinate_map3] at hz
  obtain ⟨z', hz', hzEq⟩ := hQSpec39 L' ρ _ hz
  obtain ⟨b', D', hSpec96, hDEq14⟩ := (hD.forms2 L M hM z').1 hz'
  refine ⟨D', ⟨_, b', hSpec96⟩, ?_⟩
  obtain ⟨-, -, -, -, -, hReduceD, -⟩ := cells.order_zero_constant_coeff.hReduce L g D'.toSaturatedFiltration hSpec96.2.1.1
  have h1 : S' = z'.1 := congrArg Prod.fst hzEq
  have h2 : D.coordinate9 ∘ co = ρ ∘ z'.2 := congrArg Prod.snd hzEq
  refine marked_ext_of_coordinate_box cells pointEval2 hg hDValid2 ((hStructure4 L g n D' hg hSpec96.2.1).2.2.2.2.2.2 L' ρ).1 h.1.2.1
    ((hReduceD L' ρ).2.2.1 hSpec96.1.2.1) ?_ ?_
  · show D.order_nonpos_and_gap_encard_eq = D'.order_nonpos_and_gap_encard_eq
    rw [hDEq, ← hS', h1]
    exact hSpec96.1.1.2.2.1.symm
  · refine forall_coordinate_box_of_range hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← hDEq14] at this
    rw [coordinate_map3]
    exact this

theorem marked_presentation_properties : MarkedPresentationPropertyReduction := by
  intro hStructure pointEval2 hStructure4 g n S₀ Q co cell hg hD L _ _
  have cells := hStructure.cells
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.order_zero_constant_coeff.hReduce
  refine ⟨fun M hM => ⟨?_, ?_, ?_⟩, fun M M' hM hM' hN hN' hCornerEq3 hDEq14 => ?_,
    fun O D S hO hDValid2 hDN hCornerEq3 hDEq14 => ?_⟩
  · have hx := (hD.point L (M.coordinate9 ∘ co)).2 ⟨M, hM, rfl⟩
    have hdisc := hD.discr L M Q.base hs hM.2 hM.1.2.2.1 (hM.1.2.2.2.trans hD.cells.1.symm)
    show _ ↔ M.DetectsGeometricGoodReduction fun _ : Unit => (1 : L)
    rw [detects_one_iff_exists_ne_zero hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T hTOpen hEventually
    have hBoxCoords := forall_coordinate_box_of_range (P := fun p => M.coordinate9 p ∈ T) hD.box.1 hEventually
    have imported_bound_spec := (cells.order_zero_constant_coeff.generate L T g M.toSaturatedFiltration hg hTOpen hM.1.1).2 hM.1.2.2.1
      fun p hp => hBoxCoords _ (inl_mem_coordinate_box hp)
    have hValEq14 : ∀ i j, M.val i j ∈ T := fun i =>
      ((pointEval2 L g M.toSaturatedFiltration hM.1.1).2 (M.val i) (hM.2.2 i)).2.2.2.1 T imported_bound_spec fun j hj => hBoxCoords _ (inr_mem_coordinate_box i hj)
    obtain ⟨C₀, hWitness, hMapEq12, hN, hE⟩ :=
      (hbl L g M.toSaturatedFiltration hM.1.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, imported_bound_spec j w⟩, rfl⟩
    let M₀ : PointedFiltration T g n := ⟨C₀, fun i j => ⟨M.val i j, hValEq14 i j⟩⟩
    have hMapM : M₀.map T.subtype = M := marked_model_ext hMapEq12 rfl
    refine ⟨M₀, ⟨⟨hWitness, hE hM.1.2.1, hN hM.1.2.2.1, ?_⟩, hWitness, fun i => isPoint_of_map_injective (ρ := T.subtype) Subtype.val_injective ?_⟩, hMapM⟩
    · rw [← hM.1.2.2.2, ← hMapEq12]
      rfl
    · rw [hMapEq12]
      exact hM.2.2 i
  · intro hQSpec39
    have hfin := finite_marked_section_targets cells pointEval2 hg hs hM.2
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, hSpec96⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, hSpec96.1.1.2.2.1 ▸ hSpec96⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := marked_section_descends_of_split cells pointEval2 hStructure4 hg hD hM hQSpec39 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact marked_ext_of_coordinate_box cells pointEval2 hg hM hM' hN hN' hCornerEq3
      (forall_coordinate_box_of_range hD.box.1 fun i => congrFun hDEq14 i)
  · have hBoxCoords := forall_coordinate_box_of_range (P := fun p => D.coordinate9 p ∈ O) hD.box.1 hDEq14
    have imported_bound_spec := (cells.order_zero_constant_coeff.generate L O.toSubring g D.toSaturatedFiltration hg hO hDValid2.1).2 hDN
      fun p hp => hBoxCoords _ (inl_mem_coordinate_box hp)
    have hValEq14 : ∀ i j, D.val i j ∈ O := fun i =>
      ((pointEval2 L g D.toSaturatedFiltration hDValid2.1).2 (D.val i) (hDValid2.2 i)).2.2.2.1 O.toSubring imported_bound_spec
        fun j hj => hBoxCoords _ (inr_mem_coordinate_box i hj)
    obtain ⟨D₀, hWitness, hMapEq12, hN, -⟩ :=
      (hbl L g D.toSaturatedFiltration hDValid2.1).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, imported_bound_spec j w⟩, rfl⟩
    let D₁ : PointedFiltration O g n := ⟨D₀, fun i j => ⟨D.val i j, hValEq14 i j⟩⟩
    have hMapEq : D₁.map O.subtype = D := marked_model_ext hMapEq12 rfl
    have hv₁ : D₁.IsStandard := ⟨hWitness, fun i => isPoint_of_map_injective (ρ := O.subtype) Subtype.val_injective (by rw [hMapEq12]; exact hDValid2.2 i)⟩
    refine ⟨D₁, hv₁, hMapEq, ?_⟩
    have hCellEq2 : D₁.order_nonpos_and_gap_encard_eq = cell S := by rw [← hCornerEq3, ← hMapEq12]; rfl
    show _ ↔ D₁.DetectsGeometricGoodReduction fun _ : Unit => (1 : O)
    rw [detects_one_iff_exists_unit (hD.discr O D₁ S hO hv₁ (hN hDN) hCellEq2)]
    refine exists_congr fun l => ?_
    rw [← hMapEq, coordinate_map3, Function.comp_assoc, aeval_comp_ringHom2, ValuationSubring.valuation_eq_one_iff]
    rfl

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
