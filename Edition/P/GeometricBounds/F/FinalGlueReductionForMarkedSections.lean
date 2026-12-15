/- Reading edition
Shows filtration maps commute with coordinate restriction, characterizes good-reduction
detection over fields and local rings, and proves global sections are finite and descend
along split points, yielding the final glue reduction.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements
import P.GeometricBounds.F.FiltrationUniquenessFromBoxCoefficients

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2

open ArithmeticCore.MilnorWood2.Genus2 LaurentFiltrations

variable {g : ℕ}

private theorem coordinates_map2 {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (C : SaturatedFiltration R g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).coordValue3 co = ρ ∘ C.coordValue3 co :=
  rfl

private theorem map_map2 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (ρ : R →+* R')
    (σ : R' →+* R'') (C : SaturatedFiltration R g) : (C.map ρ).map σ = C.map (σ.comp ρ) := by
  show SaturatedFiltration.mk _ _ = SaturatedFiltration.mk _ _
  congr 1

private theorem map_injective8 {R R' : Type} [CommRing R] [CommRing R'] {ρ : R →+* R'} (hρ : Function.Injective ρ)
    {C D : SaturatedFiltration R g} (h : C.map ρ = D.map ρ) : C = D := by
  obtain ⟨frobFiltration, hFrobFilt⟩ := C
  obtain ⟨signedDivisors, dirDeriv⟩ := D
  have hS : frobFiltration = signedDivisors := congrArg SaturatedFiltration.order_nonpos_and_gap_encard_eq h
  have hf : hFrobFilt = dirDeriv := by
    funext j
    ext n
    exact hρ (congrArg (fun E : SaturatedFiltration R' g => (E.f j).coeff n) h)
  rw [hS, hf]

private theorem aeval_comp_ring_hom11 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) {N : ℕ} (x : Fin N → A)
    (P : MvPolynomial (Fin N) ℤ) : MvPolynomial.aeval (ρ ∘ x) P = ρ (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem forall_mem_of_range_eq {N : ℕ} {co : Fin N → ℕ × ℤ} (h : Set.range co = coordinateBox g)
    {P : ℕ × ℤ → Prop} (hP : ∀ i, P (co i)) : ∀ p ∈ coordinateBox g, P p := by
  intro p hp
  obtain ⟨i, rfl⟩ : p ∈ Set.range co := by rw [h]; exact hp
  exact hP i

private theorem unit_condition_iff_nonzero_at_closed_points {R : Type} [CommRing R] {C : SaturatedFiltration R g} {ι : Type} {δ : ι → R}
    (h : C.DetectsGeometricGoodReduction δ) : (C.DetectsGeometricGoodReduction fun _ : Unit => (1 : R)) ↔
      ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), ∃ l, ρ (δ l) ≠ 0 := by
  constructor
  · intro h1 L _ _ ρ
    exact (h L ρ).2 ((h1 L ρ).1 ⟨(), by simp⟩)
  · intro h2 L _ _ ρ
    exact ⟨fun _ => (h L ρ).1 (h2 L ρ), fun _ => ⟨(), by simp⟩⟩

private theorem unit_condition_iff_exists_ne_zero {L : Type} [Field L] {C : SaturatedFiltration L g} {ι : Type} {δ : ι → L}
    (h : C.DetectsGeometricGoodReduction δ) : (C.DetectsGeometricGoodReduction fun _ : Unit => (1 : L)) ↔ ∃ l, δ l ≠ 0 := by
  rw [unit_condition_iff_nonzero_at_closed_points h]
  constructor
  · intro h2
    obtain ⟨l, hl⟩ := h2 (AlgebraicClosure L) (algebraMap L (AlgebraicClosure L))
    exact ⟨l, fun h0 => hl (by rw [h0, map_zero])⟩
  · rintro ⟨l, hl⟩ K _ _ ρ
    exact ⟨l, (map_ne_zero ρ).2 hl⟩

private theorem unit_condition_iff_exists_is_unit {O : Type} [CommRing O] [IsLocalRing O] {C : SaturatedFiltration O g} {ι : Type}
    {δ : ι → O} (h : C.DetectsGeometricGoodReduction δ) : (C.DetectsGeometricGoodReduction fun _ : Unit => (1 : O)) ↔ ∃ l, IsUnit (δ l) := by
  rw [unit_condition_iff_nonzero_at_closed_points h]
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

private theorem form_relation_map (cells : CellDecomposition) {R R' : Type} [CommRing R] [CommRing R'] (ρ : R →+* R') (hg : 0 < g)
    {C : SaturatedFiltration R g} (hs : IsUnit (small g : R)) (hC : C.IsStandard) {S : Finset ℕ} {b : Fin (2 * g) → R}
    {D : SaturatedFiltration R g} (h : C.IsGlobalSection S b D) : (C.map ρ).IsGlobalSection S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨hst, hN, hj⟩ := h
  obtain ⟨-, -, -, -, -, hMapEq12, -⟩ := cells.order_zero_constant_coeff.hReduce R g D hst.2.1
  refine ⟨((cells.hSeriesAux2 R g C hg hs hC).1 S b D hst).2.2 R' ρ, (hMapEq12 R' ρ).2.2.1 hN, ?_⟩
  rw [(hMapEq12 R' ρ).2.1]
  exact hj.map ρ

private theorem finite_reachable_forms (cells : CellDecomposition) {L : Type} [Field L] (hg : 0 < g) (hs : IsUnit (small g : L))
    {C : SaturatedFiltration L g} (hC : C.IsStandard) : {D : SaturatedFiltration L g | ∃ S b, C.IsGlobalSection S b D}.Finite := by
  obtain ⟨T, hT⟩ := cells.hExtensionData L (AlgebraicClosure L) g C hg hs hC
  obtain ⟨r, C', hSurj⟩ := hT ⊤ fun x _ => Algebra.mem_top
  let σ : (⊤ : Subalgebra L (AlgebraicClosure L)) →+* AlgebraicClosure L :=
    (⊤ : Subalgebra L (AlgebraicClosure L)).val.toRingHom
  refine Set.Finite.of_finite_image ((Set.finite_range fun a => (C' a).map σ).subset ?_)
    fun D _ D' _ h => map_injective8 (algebraMap L (AlgebraicClosure L)).injective h
  rintro _ ⟨D, ⟨S, b, hD⟩, rfl⟩
  have h := form_relation_map cells (algebraMap L (AlgebraicClosure L)) hg hs hC hD
  have e : C.map (algebraMap L (AlgebraicClosure L)) =
      (C.map (algebraMap L (⊤ : Subalgebra L (AlgebraicClosure L)))).map σ := by
    rw [map_map2]
    rfl
  rw [e] at h
  obtain ⟨a, ha⟩ := hSurj.2 (AlgebraicClosure L) σ S _ _ h
  exact ⟨a, ha.symm⟩

private theorem exists_form_preimage_of_is_split_along (cells : CellDecomposition) {S₀ : Finset ℕ} {Q : Cone.System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hg : 0 < g) (hD : MarkedSystemPresentation g S₀ Q co cell) {L : Type} [Field L] [CharZero L]
    {C : SaturatedFiltration L g} (hC : C.IsForm2 S₀) (hRestrict18 : Q.IsSplitAlong (C.coordValue3 co)) {L' : Type} [Field L'] (ρ : L →+* L')
    {S : Finset ℕ} {b : Fin (2 * g) → L'} {D : SaturatedFiltration L' g} (h : (C.map ρ).IsGlobalSection S b D) :
    ∃ D' : SaturatedFiltration L g, (∃ S' b', C.IsGlobalSection S' b' D') ∧ D = D'.map ρ := by
  have : CharZero L' := charZero_of_injective_ringHom ρ.injective
  obtain ⟨-, -, -, -, -, hCellAct, -⟩ := cells.order_zero_constant_coeff.hReduce L g C hC.1
  have hMapCell : (C.map ρ).IsForm2 S₀ :=
    ⟨(hCellAct L' ρ).1, fun j w hw => by show ρ (C.c j w) = 0; rw [hC.2.1 j w hw, map_zero],
      (hCellAct L' ρ).2.2.1 hC.2.2.1, hC.2.2.2⟩
  have hStandard14 : D.IsStandard := h.1.2.1
  have hCornerEq : D.order_nonpos_and_gap_encard_eq = S := h.1.2.2.1
  obtain ⟨S', hS'⟩ : S ∈ Set.range cell := by
    rw [hD.cells.2.2]
    exact ⟨hCornerEq ▸ hStandard14.card, fun i hi => hStandard14.range i (hCornerEq ▸ hi)⟩
  have hz : (S', D.coordValue3 co) ∈ Q.forms2 ((C.map ρ).coordValue3 co) :=
    (hD.forms2 L' (C.map ρ) hMapCell (S', D.coordValue3 co)).2 ⟨b, D, by rw [hS']; exact h, rfl⟩
  rw [coordinates_map2] at hz
  obtain ⟨z', hz', hzEq⟩ := hRestrict18 L' ρ _ hz
  obtain ⟨b', D', hMem161, hPointEq12⟩ := (hD.forms2 L C hC z').1 hz'
  refine ⟨D', ⟨_, b', hMem161⟩, ?_⟩
  obtain ⟨-, -, -, -, -, hCellActD, -⟩ := cells.order_zero_constant_coeff.hReduce L g D' hMem161.1.2.1
  have h1 : S' = z'.1 := congrArg Prod.fst hzEq
  have h2 : D.coordValue3 co = ρ ∘ z'.2 := congrArg Prod.snd hzEq
  refine PoleOrderUniqueness.filtration_eq_of_box_coeffs_eq cells.order_zero_constant_coeff.hReduce cells.order_zero_constant_coeff.relation hg hStandard14 (hCellActD L' ρ).1 h.2.1 ((hCellActD L' ρ).2.2.1 hMem161.2.1) ?_ ?_
  · rw [hCornerEq, ← hS', h1]
    exact hMem161.1.2.2.1.symm
  · refine forall_mem_of_range_eq hD.box.1 fun i => ?_
    have := congrFun h2 i
    rw [← hPointEq12] at this
    exact this

theorem final_glue_reduction2 : AuxiliaryEstimateOfCellDecomposition := by
  intro cells g S₀ Q co cell hg hD L _ _
  have hs : IsUnit (small g : L) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hbl := cells.order_zero_constant_coeff.hReduce
  refine ⟨fun C hC => ⟨?_, ?_, ?_⟩, fun C C' hC hC' hN hN' hCornerEq3 hPointEq12 => ?_,
    fun O D S hSCell hStandard14 hDN hCornerEq3 hPointEq12 => ?_⟩
  · have hx := (hD.point L (C.coordValue3 co)).2 ⟨C, hC, rfl⟩
    have hdisc := hD.discr L C Q.base hs hC.1 hC.2.2.1 (hC.2.2.2.trans hD.cells.1.symm)
    rw [unit_condition_iff_exists_ne_zero hdisc]
    exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
  · intro T hTGen hTCell
    have imported_bound_spec := (cells.order_zero_constant_coeff.generate L T g C hg hTGen hC.1).2 hC.2.2.1
      (forall_mem_of_range_eq hD.box.1 hTCell)
    obtain ⟨C₀, hWitness, hMapEq12, hN, hE⟩ :=
      (hbl L g C hC.1).2.2.2.2.2.2 T T.subtype Subtype.val_injective fun j w => ⟨⟨_, imported_bound_spec j w⟩, rfl⟩
    refine ⟨C₀, ⟨hWitness, hE hC.2.1, hN hC.2.2.1, ?_⟩, hMapEq12⟩
    rw [← hC.2.2.2, ← hMapEq12]
    rfl
  · intro hRestrict18
    have hfin := finite_reachable_forms cells hg hs hC.1
    refine ⟨hfin.toFinset.card, fun a => ((hfin.toFinset.equivFin).symm a).1, fun a => ?_, ?_⟩
    · obtain ⟨S, b, hMem161⟩ := hfin.mem_toFinset.1 ((hfin.toFinset.equivFin).symm a).2
      exact ⟨b, hMem161.1.2.2.1 ▸ hMem161⟩
    · intro L' _ ρ S b D h
      obtain ⟨D', hD', rfl⟩ := exists_form_preimage_of_is_split_along cells hg hD hC hRestrict18 ρ h
      refine ⟨hfin.toFinset.equivFin ⟨D', hfin.mem_toFinset.2 hD'⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
  · exact PoleOrderUniqueness.filtration_eq_of_box_coeffs_eq cells.order_zero_constant_coeff.hReduce cells.order_zero_constant_coeff.relation hg hC hC' hN hN' hCornerEq3 (forall_mem_of_range_eq hD.box.1 fun i => congrFun hPointEq12 i)
  · have imported_bound_spec := (cells.order_zero_constant_coeff.generate L O.toSubring g D hg hSCell hStandard14).2 hDN (forall_mem_of_range_eq hD.box.1 hPointEq12)
    obtain ⟨D₀, hWitness, hMapEq12, hN, -⟩ :=
      (hbl L g D hStandard14).2.2.2.2.2.2 O O.subtype Subtype.val_injective fun j w => ⟨⟨_, imported_bound_spec j w⟩, rfl⟩
    refine ⟨D₀, hWitness, hMapEq12, ?_⟩
    have hCellEq : D₀.order_nonpos_and_gap_encard_eq = cell S := by rw [← hCornerEq3, ← hMapEq12]; rfl
    rw [unit_condition_iff_exists_is_unit (hD.discr O D₀ S hSCell hWitness (hN hDN) hCellEq)]
    refine exists_congr fun l => ?_
    rw [← hMapEq12, coordinates_map2, aeval_comp_ring_hom11, ValuationSubring.valuation_eq_one_iff]
    rfl

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
