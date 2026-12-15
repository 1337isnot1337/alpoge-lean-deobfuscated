/- Reading edition
Uses field embeddings and specialisation bounds to transfer a frame’s logarithmic
derivative criterion while retaining algebraic independence and coordinate size bounds.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.E.ExtendingSpecialisationsToFieldEmbeddings
public import P.Consequences.T.TransportOfLogDerivativeVanishing
import P.Consequences.B.BoundedChartArithmetic
import P.Consequences.A.AlgebraicSizeBaseChangeAndUniqueness

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

private theorem map_aeval_option_int {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (a : A) (b : τ → A)
    (H : MvPolynomial (Option τ) ℤ) :
    φ (aeval (fun o : Option τ => o.elim a b) H) = aeval (fun o : Option τ => o.elim (φ a) fun t => φ (b t)) H := by
  refine (MvPolynomial.comp_aeval_apply (f := fun o : Option τ => o.elim a b) φ.toIntAlgHom H).trans
    (congrArg (fun z => aeval z H) (funext fun o => ?_))
  cases o <;> rfl

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem is_algebraic_adjoin_union_of_alg_of_size {E Ω n : Type} [Field E] [CharZero E] [Field Ω] [Algebra E Ω] {ξ η : n → Ω}
    {T : Finset n} (hT : AlgebraicIndependent E fun t : T => ξ t) {g : ℕ}
    (hη : ∀ l, AlgOfSize2 g (fun t : T => ξ t) (η l)) (y : IntermediateField.adjoin E (Set.range ξ ∪ Set.range η)) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range ξ)) (y : Ω) := by
  set F := IntermediateField.adjoin E (Set.range ξ)
  have hle : (IntermediateField.adjoin E (Set.range fun t : T => ξ t)).toSubalgebra ≤ F.toSubalgebra :=
    IntermediateField.toSubalgebra_le_toSubalgebra.mpr
      (IntermediateField.adjoin.mono E _ _ (Set.range_subset_iff.mpr fun t => Set.mem_range_self _))
  have hgen : ∀ z ∈ Set.range ξ ∪ Set.range η, IsAlgebraic F z := by
    rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
    · exact isAlgebraic_algebraMap (⟨ξ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩ : F)
    · exact IsAlgebraic.tower_top_of_subalgebra_le hle (DifferenceEquationsReduction.is_algebraic_adjoin_of_alg_of_size2 hT (hη l))
  have hadj := (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := F)
    (S := Set.range ξ ∪ Set.range η)).mpr hgen
  have hmem : (y : Ω) ∈ IntermediateField.adjoin F (Set.range ξ ∪ Set.range η) :=
    (IntermediateField.adjoin_le_iff (T := (IntermediateField.adjoin F (Set.range ξ ∪ Set.range η)).restrictScalars E)).mpr
      (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact IntermediateField.subset_adjoin F _ hz) y.2
  exact IntermediateField.isAlgebraic_iff.mp (hadj.isAlgebraic ⟨y, hmem⟩)

private theorem exists_point_over_intermediate_field (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (K : IntermediateField S.E Ω) {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (ho : S.ω.InChart2 o ξ) (hXiMem8 : ∀ l, ξ l ∈ K) : ∃ P : S.G.RationalPoint2 K, P.Has2 fun l => ⟨ξ l, hXiMem8 l⟩ := by
  refine importedLogForms.RationalPoint2.exists_point_of_equations S.homogeneous (fun i => ?_) ⟨o, ho.1, fun h => ?_⟩
  · apply Subtype.val_injective
    have h := MvPolynomial.comp_aeval_apply (f := fun l => (⟨ξ l, hXiMem8 l⟩ : K)) (K.val.restrictScalars S.k) (S.ρ i)
    exact h.trans ((ho.2.2 i).trans rfl)
  · have h' := congrArg Subtype.val h
    exact one_ne_zero ((ho.2.1.symm.trans h').trans rfl)

theorem exists_transferred_frame_of_spec {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hSpecialisation : SpecialisationSizeBound G) (S : ProductCompatibility) (g : ℕ)
    {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))}
    (Ψ : S.SpecialisationSubgroupData g P o ξ T) {Ω₁ : Type} [Field Ω₁] [CharZero Ω₁] [IsAlgClosed Ω₁] [Algebra S.k Ω₁]
    [Algebra S.E Ω₁] [IsScalarTower S.k S.E Ω₁] {ι : Type} [Fintype ι] (W : ι → Ω₁) (T' : Finset ι)
    (specialPoint : ι → S.E) (m : ℕ) (hind : AlgebraicIndependent S.E fun t : T' => W t)
    (hsize : ∀ i, AlgOfSize2 m (fun t : T' => W t) (W i)) (hspec : SpecializesPolynomialRelations S.E W specialPoint)
    (hNonvanish19 : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval W h ≠ 0 → aeval specialPoint h ≠ 0)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (hr : S.r + 1 ≤ m) (coordIndex3 : Fin (S.r + 1) → ι) (basePoint38 : S.G.RationalPoint2 Ω₁)
    (hHasCoords : basePoint38.Has2 fun l => W (coordIndex3 l)) (hInChart2 : S.ω.InChart2 o fun l => W (coordIndex3 l)) (x : S.G.RationalPoint2 S.E)
    (w : Fin (S.r + 1) → S.E) (hxw : x.Has2 w) (hSpecAgree : ∀ l, specialPoint (coordIndex3 l) = w l) {e : ℕ} (he : G m ≤ e)
    (hgen : ImportedGeneralCase e ξ T w) :
    ∃ (coords11 : Fin (S.r + 1) → Ω₁) (Q₀ : S.G.RationalPoint2 Ω₁), Q₀.Has2 coords11 ∧ S.ω.InChart2 o coords11 ∧ S.specialisations (basePoint38 - Q₀) = Ψ.H ∧
      (∀ D : Derivation S.E Ω₁ Ω₁, (∀ b, ∑ a, Ψ.lam b a • S.logDerivative D basePoint38 a = 0) → ∀ l, D (coords11 l) = 0) ∧
      (∀ v : Fin S.ω.g → S.E, (∀ b, ∑ a, Ψ.lam b a * v a = 0) ↔
        ∃ D : Derivation S.E Ω₁ Ω₁, S.logDerivative D basePoint38 = fun a => algebraMap S.E Ω₁ (v a)) ∧
      AlgebraicIndependent ℚ (fun t : T => W (coordIndex3 t)) ∧ ∀ l, AlgOfSize2 g (fun t : T => W (coordIndex3 t)) (coords11 l) := by
  classical
  obtain ⟨hPderivDegree, hHas, hSizeInput, hXiSize⟩ := Ψ.sized
  have hGAux : G m ≤ G^[50] m := by
    have h := hG.iterate_growth_le_tower (i := 1) (j := 50) (b := m) (b' := m) (by norm_num) le_rfl
    rwa [Function.iterate_one] at h
  have hImportedGeneralCase : ImportedGeneralCase (G m) W T' specialPoint := general_case_of_bounded_nonvanishing hspec hind fun h hb => hNonvanish19 h (hb.mono hGAux)
  have hWCoord : W (coordIndex3 o) = 1 := hInChart2.2.1
  have hwo : w o = 1 := by
    have h1 := hspec (X (coordIndex3 o) - 1) (by simp [hWCoord])
    rw [← hSpecAgree o]
    simpa [sub_eq_zero] using h1
  have hx : x ∈ S.specialisations P := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hHas hxw hPderivDegree.2.1 hwo).2 hgen.1
  have hPs : P.Specialises2 S.E basePoint38 :=
    hSpecialisation S m Ω Ω₁ P o ξ T hr (Ψ.sized.mono hgm) ι W T' specialPoint hcard hind hImportedGeneralCase basePoint38 x (fun l => X (coordIndex3 l))
      (fun l => W (coordIndex3 l)) (by simpa using hHasCoords) (by simpa [hSpecAgree] using hxw) hHasCoords (fun l => hsize (coordIndex3 l)) hx
  have hPsProp : SpecializesPolynomialRelations S.E ξ fun l => W (coordIndex3 l) :=
    (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hHas hHasCoords hPderivDegree.2.1 hWCoord).1 hPs
  have hIndepT : AlgebraicIndependent ℚ fun t : T => W (coordIndex3 t) := by
    by_contra hCoordinateDependence
    have hIndepTPrime : AlgebraicIndependent ℚ fun t : T' => W t := (S.algebraic_independent_iff_rat _).1 hind
    have hTowerBound : IndependentParameterField.StructuralData { K := Ω₁, τ := T', y := fun t : T' => W t, indep := hIndepTPrime } m
        (fun t : T => W (coordIndex3 t)) := by
      refine ⟨?_, ?_, fun t => hsize _⟩
      · exact (Fintype.card_subtype_le _).trans hcard
      · exact (Fintype.card_subtype_le _).trans ((Fintype.card_fin _).le.trans hr)
    obtain ⟨H, hHNeZero7, hHSpec18, hHSpec21⟩ := (hT.1.2.2.1 : Size2.HasTranscendenceBound G) _ m T _ hTowerBound hCoordinateDependence
    refine hgen.2 ⟨H, hHNeZero7, hHSpec18.mono he, ?_⟩
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun t : T => coordIndex3 t) H))
      (by rw [aeval_map_algebraMap, aeval_rename]; exact hHSpec21)
    rw [aeval_map_algebraMap, aeval_rename] at h1
    simpa [Function.comp_def, hSpecAgree] using h1
  have hIndepOverE : AlgebraicIndependent S.E fun t : T => W (coordIndex3 t) := (S.algebraic_independent_iff_rat _).2 hIndepT
  set K := IntermediateField.adjoin S.E (Set.range ξ ∪ Set.range Ψ.η)
  have hXiMem8 : ∀ l, ξ l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inl ⟨l, rfl⟩)
  have hEtaMem : ∀ l, Ψ.η l ∈ K := fun l => IntermediateField.subset_adjoin _ _ (Or.inr ⟨l, rfl⟩)
  have hK : ∀ y : K, IsAlgebraic (IntermediateField.adjoin S.E (Set.range ξ)) (y : Ω) :=
    is_algebraic_adjoin_union_of_alg_of_size hSizeInput Ψ.has_transfer.2.2
  obtain ⟨f, hf⟩ := exists_alg_hom_extending_specialisation ξ (fun l => W (coordIndex3 l)) T
    (fun l => DifferenceEquationsReduction.is_algebraic_adjoin_of_alg_of_size2 hSizeInput (hXiSize l)) hPsProp hIndepOverE K hXiMem8 hK
  obtain ⟨liftedP, hPK⟩ := exists_point_over_intermediate_field S K hPderivDegree hXiMem8
  obtain ⟨liftedPoly, hLiftProp⟩ := exists_point_over_intermediate_field S K Ψ.has_transfer.1 hEtaMem
  have hMapP : S.G.map S.homogeneous (K.val.restrictScalars S.k) liftedP = P :=
    (S.G.map_has_coords S.homogeneous _ hPK).ext hHas
  have hMapQ : S.G.map S.homogeneous (K.val.restrictScalars S.k) liftedPoly = Ψ.Q :=
    (S.G.map_has_coords S.homogeneous _ hLiftProp).ext Ψ.has_transfer.2.1
  have hMappedCoords2 : basePoint38.Has2 fun l => f ⟨ξ l, hXiMem8 l⟩ := by simpa only [hf] using hHasCoords
  have hMapPoint : S.G.map S.homogeneous (f.restrictScalars S.k) liftedP = basePoint38 :=
    (S.G.map_has_coords S.homogeneous _ hPK).ext hMappedCoords2
  obtain ⟨Q₀, hQ0⟩ : ∃ Q₀, S.G.map S.homogeneous (f.restrictScalars S.k) liftedPoly = Q₀ := ⟨_, rfl⟩
  have hQCoords : Q₀.Has2 fun l => f ⟨Ψ.η l, hEtaMem l⟩ := hQ0 ▸ S.G.map_has_coords S.homogeneous _ hLiftProp
  refine ⟨fun l => f ⟨Ψ.η l, hEtaMem l⟩, Q₀, hQCoords, ⟨Ψ.has_transfer.1.1, ?_, importedLogForms.RationalPoint2.Has2.satisfies_equations S.homogeneous hQCoords⟩,
    ?_, fun D hD l => ?_, fun v => ?_, hIndepT, fun l => ?_⟩
  · change f ⟨Ψ.η o, hEtaMem o⟩ = 1
    rw [show (⟨Ψ.η o, hEtaMem o⟩ : K) = 1 from Subtype.ext Ψ.has_transfer.1.2.1, map_one]
  · have h1 : P - Ψ.Q = S.G.map S.homogeneous (K.val.restrictScalars S.k) (liftedP - liftedPoly) := by
      rw [map_sub, hMapP, hMapQ]
    have h2 : basePoint38 - Q₀ = S.G.map S.homogeneous (f.restrictScalars S.k) (liftedP - liftedPoly) := by
      rw [map_sub, hMapPoint, hQ0]
    rw [h2, S.locus_map_eq, ← Ψ.hHyp3, h1, S.locus_map_eq]
  · exact deriv_vanish_of_log_relations_map S K f hHas hPderivDegree hXiMem8 Ψ.lam ⟨Ψ.η l, hEtaMem l⟩ (fun D' hD' => Ψ.mapColumn D' hD' l) hMappedCoords2 D hD
  · have e1 := S.exists_derivation_map_iff K.val liftedP v
    rw [hMapP] at e1
    have e2 := S.exists_derivation_map_iff f liftedP v
    rw [hMapPoint] at e2
    exact (Ψ.frame v).trans (e1.trans e2.symm)
  · obtain ⟨H, hHNeZero7, hHSpec18, hHSpec21⟩ := Ψ.has_transfer.2.2 l
    refine ⟨H, hHNeZero7, hHSpec18, ?_⟩
    have hK0 : aeval (fun o : Option T => o.elim (⟨Ψ.η l, hEtaMem l⟩ : K) fun t => ⟨ξ t, hXiMem8 t⟩) H = 0 :=
      Subtype.val_injective ((map_aeval_option_int K.val.toRingHom _ _ H).trans hHSpec21)
    have h := map_aeval_option_int f.toRingHom (⟨Ψ.η l, hEtaMem l⟩ : K) (fun t : T => ⟨ξ t, hXiMem8 t⟩) H
    rw [hK0, map_zero] at h
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf] at h
    exact h.symm

end ArithmeticResults.LogCotangent2.FramePeriodReduction
