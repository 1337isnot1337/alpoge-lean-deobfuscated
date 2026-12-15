/- Reading edition
Defines the relative algebraic closure over a tuple as an intermediate field over the
algebraic base, proves naturality of integer polynomial renamings, and constructs a slice
point decomposing a translated sum.
-/

module
public import P.Consequences.B.BoundedChartArithmetic
public import P.Consequences.A.AlgebraicSizeBaseChangeAndUniqueness
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.G.GroupSumCoordinateSizeBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
open MvPolynomial ArithmeticCore.V.Vojta importedLogForms

variable (S : ProductCompatibility) {K₀ L Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
  [Field Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]


def relAlgClosure {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {τ : Type} (u : τ → Ω) : IntermediateField S.E Ω :=
  (_root_.algebraicClosure (gen u) Ω).toSubfield.toIntermediateField fun e => by
    haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
    show algebraMap S.E Ω e ∈ _root_.algebraicClosure (gen u) Ω
    rw [mem_algebraicClosure_iff]
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) e).algebraMap (A := Ω)).tower_top (gen u)

theorem mem_relAlgClosure_iff {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {τ : Type} (u : τ → Ω) (z : Ω) : z ∈ relAlgClosure S u ↔ IsAlgebraic (gen u) z :=
  mem_algebraicClosure_iff

theorem isAlgebraic_adjoin_rat_of_base {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] {τ : Type} {v : τ → Ω}
    (hWitness : AlgebraicIndependent ℚ v) {x : Ω} (h : IsAlgebraic (IntermediateField.adjoin S.E (Set.range v)) x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range v)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff] at h ⊢
  by_contra hx
  have h1 : AlgebraicIndependent ℚ (fun o : Option τ => o.elim x v) := (hWitness.option_iff_transcendental x).2 hx
  have h2 := (ProductCompatibility.algebraic_independent_iff_rat S (L := Ω) _).2 h1
  exact ((((ProductCompatibility.algebraic_independent_iff_rat S (L := Ω) v).2 hWitness).option_iff_transcendental x).1 h2) h

theorem aeval_int_mem_subfield {Ω : Type} [Field Ω] (K : Subfield Ω) {σ : Type} (y : σ → Ω) (hy : ∀ s, y s ∈ K)
    (p : MvPolynomial σ ℤ) : aeval y p ∈ K := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem K a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy s)

theorem map_aeval_int2 {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x : σ → A)
    (p : MvPolynomial σ ℤ) : f (aeval x p) = aeval (fun s => f (x s)) p :=
  (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 f.toIntAlgHom x p).symm

theorem optionEquivLeft_rename_option_map {σ τ : Type} (f : σ → τ) (p : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ τ (rename (Option.map f) p) = Polynomial.map (rename f : MvPolynomial σ ℤ →ₐ[ℤ] MvPolynomial τ ℤ).toRingHom (optionEquivLeft ℤ σ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem exists_slice_of_third_eq {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hExistsPoint5 : BoundedSpecialisation2 G) {g : ℕ} {θ : S.k}
    (hS : S.DataAndLawsOfSize g θ) (Z : S.G.RationalPoint2 K₀) (chartIndex4 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) (δ : S.G.RationalPoint2 L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) (hδ : S.PointOfSize g δ o b T)
    (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (indexedWittVariables : Fin (S.r + 1) → Ω) (t : Finset (Fin (S.r + 1)))
    (hxh : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Has2 indexedWittVariables) (hxo : indexedWittVariables chartIndex4 = 1)
    (hSpecializes5 : SpecializesPolynomialRelations S.E ζ indexedWittVariables) (hZetaSpec9 : SpecializesPolynomialRelations S.E indexedWittVariables ζ) (htSpec5 : t ⊆ T₀)
    (hAlgIndep23 : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => indexedWittVariables s) fun s : t => i₀ (ζ s)))
    (hva : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => indexedWittVariables s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => indexedWittVariables s) fun s : t => i₀ (ζ s)))) (i₁ (b l)))
    (hyi : AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s))) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra S.k C) (_ : Algebra S.E C) (_ : IsScalarTower S.k S.E C)
      (_ : Algebra C Ω) (_ : IsScalarTower S.E C Ω) (_ : IsScalarTower S.k C Ω) (κ : S.G.RationalPoint2 C)
      (siteCoords : Fin (S.r + 1) → C) (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)),
      κ.Has2 siteCoords ∧ siteCoords chartIndex4 = 1 ∧ (∀ l, UnivariateCoefficientBound (G^[40] g) (R l)) ∧ (∀ l, aeval ζ (R l).leadingCoeff ≠ 0) ∧
      (∀ l, (R l).eval₂ (aeval indexedWittVariables).toRingHom (algebraMap C Ω (siteCoords l)) = 0) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E (siteCoords '' ↑(T₀ \ t))) (siteCoords l)) ∧
      δ.Specialises2 S.E ((S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) -
        S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) κ) := by
  classical
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap S.k Ω).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hZc := hDataZ.1
  have hInterpAux := hDataZ.2.1
  have hInterpEval := hDataZ.2.2.1
  have hbc := hδ.1
  have hDeltaSpec := hδ.2.1
  have hRankSuccLe : S.r + 1 ≤ g := by obtain ⟨_, hd, -⟩ := hS; exact hd.2.2.2.1
  choose H hHNeZero12 hHBounded2 hEstimate11 using hDataZ.2.2.2
  let lead : Fin (S.r + 1) → MvPolynomial T₀ ℤ := fun l => (optionEquivLeft ℤ T₀ (H l)).leadingCoeff
  have hLeadNeZero : ∀ l, lead l ≠ 0 := fun l => by
    simp only [lead, ne_eq, Polynomial.leadingCoeff_eq_zero]
    exact fun h => hHNeZero12 l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
  have hLeadBounded : ∀ l, Bounded2 g (lead l) := fun l => (hHBounded2 l).coeff_option_equiv_left _
  let ζ' : Fin (S.r + 1) → Ω := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → Ω := fun l => i₁ (b l)
  have hi₀ : Function.Injective i₀ := i₀.toRingHom.injective
  have hLeadEvalNeZero : ∀ l, aeval (fun s : T₀ => ζ' s) (lead l) ≠ 0 := fun l => by
    have h := aeval_int_ne_zero_of_algIndep hInterpEval (hLeadNeZero l)
    intro h0
    apply h
    apply hi₀
    rw [map_zero, ← h0]
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i₀.restrictScalars ℤ) _ _).symm
  let u₀ : T₀ → Ω := fun s => indexedWittVariables s
  have hxi : AlgebraicIndependent S.E u₀ := hAlgIndep23.comp Sum.inl Sum.inl_injective
  have hU0AlgIndep : AlgebraicIndependent ℚ u₀ := (ProductCompatibility.algebraic_independent_iff_rat S u₀).1 hxi
  have hxs : ∀ l, AlgOfSize2 g u₀ (indexedWittVariables l) := fun l => by
    refine ⟨H l, hHNeZero12 l, hHBounded2 l, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := hSpecializes5 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) (H l)))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact hEstimate11 l)
    rw [aeval_map_algebraMap, aeval_rename, ← e indexedWittVariables] at h1
    exact h1
  let adjoinField : IntermediateField S.E Ω := relAlgClosure S u₀
  haveI scalarTower3 : IsScalarTower S.k adjoinField Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hxC : ∀ l, indexedWittVariables l ∈ adjoinField := fun l => (mem_relAlgClosure_iff S u₀ _).2 (is_algebraic_adjoin_of_alg_of_size2 hU0AlgIndep (hxs l))
  let u : T₀ → adjoinField := fun s => ⟨indexedWittVariables s, hxC s⟩
  let tt : t → Ω := fun s => ζ' s
  let w : Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω :=
    Sum.elim ζ' (Sum.elim b₁ fun l => (aeval (fun s : T₀ => ζ' s) (lead l))⁻¹)
  let y : T₀ ⊕ T → Ω := Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)
  have hyRatIndependent : AlgebraicIndependent ℚ y := (ProductCompatibility.algebraic_independent_iff_rat S y).1 hyi
  obtain ⟨hSumRep, hAlgOfSize, hSizeLe, hBoundSpec⟩ := sum_rep_algOfSize_bound S hG hT hS Z chartIndex4 ζ T₀ hDataZ δ o b T hδ i₀ i₁ indexedWittVariables hxh hxo hyRatIndependent
  let v : T₀ ⊕ t → Ω := Sum.elim (fun s => algebraMap adjoinField Ω (u s)) tt
  have hVAlgIndep : AlgebraicIndependent ℚ v := (ProductCompatibility.algebraic_independent_iff_rat S v).1 hAlgIndep23
  have hT₀ : Fintype.card T₀ ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T₀).trans (by simp)
  have hCardTLe : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ T).trans (by simp)
  have htc : Fintype.card t ≤ S.r + 1 := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ t).trans (by simp)
  have h5 : 5 * g ≤ G^[4] g := by
    have h1 := hG.thousand_le_iterate g
    have h2 := hG.le_growth_iterate 2 g
    have := hG.val_prod_le_add (i := 2) (b := g) (x := 5) (y := g) (by omega) h2
    exact this.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)
  have hσ : Fintype.card (T₀ ⊕ T) ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hτ : Fintype.card (T₀ ⊕ t) + 1 ≤ G^[4] g := by rw [Fintype.card_sum]; omega
  have hvs : ∀ i, AlgOfSize2 (G^[4] g) y (v i) := by
    rintro (s | s)
    · exact hSizeLe s
    · exact hSumRep s
  let F : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range v)
  have hwa : ∀ j, IsAlgebraic F (w j) := by
    have hmem : ∀ l, ζ' l ∈ _root_.algebraicClosure F Ω := fun l => mem_algebraicClosure_iff.2 (hva l).1
    rintro (l | l | l)
    · exact (hva l).1
    · exact (hva l).2
    · refine mem_algebraicClosure_iff.1 (inv_mem ?_)
      exact aeval_int_mem_subfield (_root_.algebraicClosure F Ω).toSubfield (fun s : T₀ => ζ' s) (fun s => hmem s) (lead l)
  have hWAlgOfSize : ∀ j, AlgOfSize2 (G (G^[4] g)) v (w j) := by
    rintro (l | l | l)
    · exact algOfSize_change_base2 hT.1.2.2.1 hyRatIndependent hσ hτ hvs (hSumRep l) (isAlgebraic_adjoin_rat_of_base S hVAlgIndep (hwa (.inl l)))
    · exact algOfSize_change_base2 hT.1.2.2.1 hyRatIndependent hσ hτ hvs (hAlgOfSize l) (isAlgebraic_adjoin_rat_of_base S hVAlgIndep (hwa (.inr (.inl l))))
    · exact algOfSize_change_base2 hT.1.2.2.1 hyRatIndependent hσ hτ hvs (hBoundSpec (lead l) (hLeadBounded l) (hLeadEvalNeZero l))
        (isAlgebraic_adjoin_rat_of_base S hVAlgIndep (hwa (.inr (.inr l))))
  have hCardLe : Fintype.card T₀ + Fintype.card t +
      Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) ≤ G (G^[4] g) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := hG.lowerTail (G^[4] g)
    omega
  have hRangeIffAlg : ∀ z, z ∈ (algebraMap adjoinField Ω).range ↔ IsAlgebraic (gen fun i => algebraMap adjoinField Ω (u i)) z := by
    intro z
    constructor
    · rintro ⟨z', rfl⟩
      exact (mem_relAlgClosure_iff S u₀ _).1 z'.2
    · intro h
      exact ⟨⟨z, (mem_relAlgClosure_iff S u₀ z).2 h⟩, rfl⟩
  obtain ⟨a, ha0, haBound, hInitialBound⟩ := hExistsPoint5 (G (G^[4] g)) Ω adjoinField T₀ t _ u tt w hCardLe hVAlgIndep hRangeIffAlg hWAlgOfSize
  obtain ⟨c, hcle, hc0⟩ := exists_nat_eval_ne_zero_le_total_degree ha0
  obtain ⟨w', hWBound, hspec⟩ := hInitialBound (G (G (G^[4] g))) c (hG.lowerTail _).le (fun i => (hcle i).trans haBound) hc0
  let combinedFamily : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω := Sum.elim tt w
  let liftedFamily : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → Ω :=
    fun j => algebraMap adjoinField Ω (Sum.elim (fun i => (c i : adjoinField)) w' j)
  have hRelationsTransfer : ∀ q : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) adjoinField, aeval combinedFamily q = 0 → aeval liftedFamily q = 0 := by
    intro q hq
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom adjoinField adjoinField Ω) _ q).trans (by rw [hspec q hq, map_zero])
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := adjoinField) combinedFamily liftedFamily hRelationsTransfer
  let A : Subalgebra adjoinField Ω :=
    (aeval combinedFamily : MvPolynomial (t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1))) adjoinField →ₐ[adjoinField] Ω).range
  let el : t ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1) ⊕ Fin (S.r + 1)) → A := fun j => ⟨combinedFamily j, X j, aeval_X combinedFamily j⟩
  let valHom : A →ₐ[S.E] Ω := A.val.restrictScalars S.E
  let liftMap : A →ₐ[S.E] Ω := φ.restrictScalars S.E
  have hValInjective : Function.Injective valHom := Subtype.val_injective
  letI : Algebra S.k A := ((algebraMap S.E A).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let middleCoord : Fin (S.r + 1) → A := fun l => el (.inr (.inl l))
  let lastCoord : Fin (S.r + 1) → A := fun l => el (.inr (.inr (.inl l)))
  let siteCoords : Fin (S.r + 1) → adjoinField := fun l => w' (.inl l)
  have hPhiCoord : ∀ l, φ (middleCoord l) = algebraMap adjoinField Ω (siteCoords l) := fun l => hφ _
  have hAevalComm : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      φ (aeval e p) = aeval (fun s => φ (e s)) p := fun e p =>
    (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (liftMap.restrictScalars S.k) e p).symm
  have hAevalComm2 : ∀ {σ : Type} (e : σ → A) (p : MvPolynomial σ S.k),
      ((aeval e p : A) : Ω) = aeval (fun s => (e s : Ω)) p := fun e p =>
    (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (valHom.restrictScalars S.k) e p).symm
  have hCoordRelations : ∀ i, aeval middleCoord (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [hAevalComm2]
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i₀.restrictScalars S.k) ζ (S.ρ i)).trans
      (by simp [hZc.2.2 i]))
  have hBRelations : ∀ i, aeval lastCoord (S.ρ i) = 0 := fun i => Subtype.ext (by
    rw [hAevalComm2]
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (i₁.restrictScalars S.k) b (S.ρ i)).trans
      (by simp [hbc.2.2 i]))
  have hImageRelations : ∀ i, aeval siteCoords (S.ρ i) = 0 := fun i => by
    apply (algebraMap adjoinField Ω).injective
    rw [map_zero]
    refine (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.k adjoinField Ω) siteCoords (S.ρ i)).symm.trans ?_
    have e : (fun l => IsScalarTower.toAlgHom S.k adjoinField Ω (siteCoords l)) = fun l => φ (middleCoord l) :=
      funext fun l => (hPhiCoord l).symm
    rw [e, ← hAevalComm, hCoordRelations i, map_zero]
  have hZCoordOne : middleCoord chartIndex4 = 1 := Subtype.ext (by show i₀ (ζ chartIndex4) = 1; rw [hZc.2.1, map_one])
  have hBasePointOne : siteCoords chartIndex4 = 1 := (algebraMap adjoinField Ω).injective (by rw [← hPhiCoord, hZCoordOne, map_one, map_one])
  obtain ⟨κ, hκ⟩ : ∃ κ : S.G.RationalPoint2 adjoinField, κ.Has2 siteCoords :=
    RationalPoint2.exists_point_of_equations S.homogeneous hImageRelations ⟨chartIndex4, hZc.1, by rw [hBasePointOne]; exact one_ne_zero⟩
  have hBCoordOne : lastCoord o = 1 := Subtype.ext (by show i₁ (b o) = 1; rw [hbc.2.1, map_one])
  obtain ⟨point, hMappedCoords⟩ : ∃ p : S.G.RationalPoint2 Ω, p.Has2 fun l => φ (lastCoord l) :=
    RationalPoint2.exists_point_of_equations S.homogeneous (fun i => by rw [← hAevalComm, hBRelations i, map_zero])
      ⟨o, hbc.1, by show φ (lastCoord o) ≠ 0; rw [hBCoordOne, map_one]; exact one_ne_zero⟩
  obtain ⟨J, hJSpec, -⟩ := S.exists_coupling valHom hValInjective liftMap
  have hZ' : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z).Has2 fun l => valHom (middleCoord l) :=
    S.G.map_has_coords S.homogeneous _ hInterpAux
  have hDeltaHas : (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Has2 fun l => valHom (lastCoord l) :=
    S.G.map_has_coords S.homogeneous _ hDeltaSpec
  have hka : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k adjoinField Ω) κ).Has2 fun l => liftMap (middleCoord l) := by
    have e : (fun l => liftMap (middleCoord l)) = fun l => IsScalarTower.toAlgHom S.k adjoinField Ω (siteCoords l) := funext hPhiCoord
    rw [e]
    exact S.G.map_has_coords S.homogeneous _ hκ
  have h1 := J.add_mem ((hJSpec _ _).2 ⟨middleCoord, hZ', hka⟩) ((hJSpec _ _).2 ⟨lastCoord, hDeltaHas, hMappedCoords⟩)
  obtain ⟨z₂, hz₂, hzRep2⟩ := (hJSpec _ _).1 h1
  let z₃ : Fin (S.r + 1) → A := fun l => algebraMap adjoinField A ⟨indexedWittVariables l, hxC l⟩
  have hSumHas : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Has2 fun l => valHom (z₃ l) := hxh
  have hSumHas2 : (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
      S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).Has2 fun l => liftMap (z₃ l) := by
    have e : (fun l => liftMap (z₃ l)) = indexedWittVariables := funext fun l => φ.commutes _
    rw [e]
    exact hxh
  have hsum := point_eq_of_compatible_reps (valHom.restrictScalars S.k) hValInjective (liftMap.restrictScalars S.k) z₂ z₃ hz₂ hSumHas hzRep2 hSumHas2
  have hCoordEqC : ∀ (s : T₀) (hs : (s : Fin (S.r + 1)) ∈ t), siteCoords s = (c ⟨s, hs⟩ : adjoinField) := fun s hs => by
    apply (algebraMap adjoinField Ω).injective
    rw [← hPhiCoord]
    have e : middleCoord s = el (.inl ⟨s, hs⟩) := Subtype.ext rfl
    rw [e]
    exact hφ _
  have hHVanish : ∀ l, aeval (fun o : Option T₀ => o.elim (middleCoord l) fun s : T₀ => middleCoord s) (H l) = 0 := fun l => by
    apply hValInjective
    rw [map_zero]
    refine (map_aeval_int2 valHom.toRingHom _ _).trans ?_
    have e : (fun o : Option T₀ => valHom.toRingHom (o.elim (middleCoord l) fun s : T₀ => middleCoord s)) =
        fun o => i₀.toRingHom (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e, ← map_aeval_int2, hEstimate11 l, map_zero]
  have hka : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (siteCoords '' ↑(T₀ \ t))) (siteCoords l) := by
    intro l
    refine isAlgebraic_of_aeval_option_zero _ (fun s : T₀ => siteCoords s) (fun s => ?_) (siteCoords l) (H l) ?_ ?_
    · by_cases hs : (s : Fin (S.r + 1)) ∈ t
      · rw [hCoordEqC s hs]
        exact natCast_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨s, by simp [s.2, hs], rfl⟩
    · apply (algebraMap adjoinField Ω).injective
      rw [map_zero, map_aeval_int2]
      have e : (fun o : Option T₀ => algebraMap adjoinField Ω (o.elim (siteCoords l) fun s : T₀ => siteCoords s)) =
          fun o => φ.toRingHom (o.elim (middleCoord l) fun s : T₀ => middleCoord s) := by
        funext o
        cases o <;> simp [hPhiCoord]
      rw [e, ← map_aeval_int2, hHVanish l, map_zero]
    · intro h0
      have hWitness : aeval (fun s : T₀ => middleCoord s) (lead l) * el (.inr (.inr (.inr l))) = 1 := by
        apply hValInjective
        rw [map_mul, map_one]
        refine Eq.trans ?_ (mul_inv_cancel₀ (hLeadEvalNeZero l))
        congr 1
        exact (map_aeval_int2 valHom.toRingHom _ _)
      have h2 := congrArg φ hWitness
      rw [map_mul, map_one] at h2
      have h3 : φ (aeval (fun s : T₀ => middleCoord s) (lead l)) = 0 := by
        rw [show φ (aeval (fun s : T₀ => middleCoord s) (lead l)) = φ.toRingHom (aeval (fun s : T₀ => middleCoord s) (lead l)) from rfl,
          map_aeval_int2]
        have e : (fun s : T₀ => φ.toRingHom (middleCoord s)) = fun s : T₀ => algebraMap adjoinField Ω (siteCoords s) :=
          funext fun s => hPhiCoord s
        rw [e, ← map_aeval_int2, h0, map_zero]
      rw [h3, zero_mul] at h2
      exact zero_ne_one h2
  choose H' hHPrimeNeZero hPolyBound10 hPrimeEvalZero using fun l => hWBound (Sum.inl l)
  let R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ) :=
    fun l => optionEquivLeft ℤ (Fin (S.r + 1)) (rename (Option.map Subtype.val) (H' l))
  have hle : G (G (G (G^[4] g))) ≤ G^[40] g := hG.iterate_growth_le_tower (i := 7) (j := 40) (by norm_num) le_rfl
  have hRb : ∀ l, UnivariateCoefficientBound (G^[40] g) (R l) := fun l => by
    have hb := (hPolyBound10 l).rename (Option.map Subtype.val)
    refine ⟨?_, fun k => (hb.coeff_option_equiv_left k).mono hle⟩
    rw [natDegree_optionEquivLeft]
    exact ((degreeOf_le_totalDegree _ _).trans hb.1).trans hle
  have hLeadCoeffEvalNe : ∀ l, aeval ζ (R l).leadingCoeff ≠ 0 := fun l => by
    have hLeadCoeffNe : (optionEquivLeft ℤ T₀ (H' l)).leadingCoeff ≠ 0 := by
      rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
      exact fun h => hHPrimeNeZero l ((optionEquivLeft ℤ T₀).injective (h.trans (map_zero _).symm))
    simp only [R, optionEquivLeft_rename_option_map]
    rw [Polynomial.leadingCoeff_map_of_injective (rename_injective _ Subtype.val_injective)]
    erw [aeval_rename]
    exact aeval_int_ne_zero_of_algIndep hInterpEval hLeadCoeffNe
  have hR : ∀ l, (R l).eval₂ (aeval indexedWittVariables).toRingHom (algebraMap adjoinField Ω (siteCoords l)) = 0 := fun l => by
    simp only [R]
    rw [eval_two_option_equiv_left_eq_aeval, aeval_rename]
    have e : (fun o : Option (Fin (S.r + 1)) => o.elim (algebraMap adjoinField Ω (siteCoords l)) indexedWittVariables) ∘ Option.map Subtype.val =
        fun o : Option T₀ => (algebraMap adjoinField Ω) (o.elim (w' (.inl l)) u) := by
      funext o
      cases o <;> rfl
    rw [e, ← map_aeval_int2, hPrimeEvalZero l, map_zero]
  have hδδ' : δ.Specialises2 S.E (S.G.map S.homogeneous (i₁.restrictScalars S.k) δ) := by
    refine (RationalPoint2.specialises_iff_normalized_aeval hDeltaSpec (S.G.map_has_coords S.homogeneous _ hDeltaSpec) hbc.2.1
      (by simp [hbc.2.1])).2 fun q hq => ?_
    exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 i₁ b q).trans (by rw [hq, map_zero])
  have hSpecialises3 := RationalPoint2.specialises_of_common_coordinates valHom hValInjective liftMap lastCoord hDeltaHas hMappedCoords
  refine ⟨adjoinField, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, scalarTower3, κ, siteCoords,
    R, hκ, hBasePointOne, hRb, hLeadCoeffEvalNe, hR, hka, ?_⟩
  rw [← hsum, add_sub_cancel_left]
  exact hδδ'.trans hSpecialises3

end ArithmeticResults.LogCotangent2.DifferenceEquationsReduction
