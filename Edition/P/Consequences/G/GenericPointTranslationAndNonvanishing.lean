/- Reading edition
Establishes nonvanishing under changes of projective representatives and constructs
field-valued specializations avoiding a prescribed nonzero element of a finite type
domain.
-/

module
public import P.Consequences.T.TranscendenceDegreeOfTranslatedPoints
public import P.Consequences.F.FiniteIntegralTranslateCover
public import P.Consequences.C.CompositumSpecialisationDifferences

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace GenericPointTranslateCover
open MvPolynomial importedLogForms
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}

theorem specialises_map_base_change2 (G : ω.importedGroupLaw) (hρ : Homogeneous2 ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.RationalPoint2 K}
    {p : G.RationalPoint2 E} (h : P.Specialises2 E p) : P.Specialises2 E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.map_has_coords hρ (IsScalarTower.toAlgHom k E L) (RationalPoint2.has_rep p)
  obtain ⟨u, -, hrep⟩ := hm.exists_finite_approx_smul (RationalPoint2.has_rep (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem aeval_partial_left_tower {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have hAevalEq : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [hAevalEq, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem exists_algHom_apply_ne_zero {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, hIndexJ⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J hIndexJ => h J hIndexJ)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem homogeneous_ne_zero_of_same_point {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.RationalPoint2 L}
    {y y' : Fin (r + 1) → L} (hy : V.Has2 y) (hy' : V.Has2 y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.exists_finite_approx_smul hy'
  rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem aeval_mem_valuation_subring4 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end GenericPointTranslateCover

open MvPolynomial importedLogForms

theorem generic_point_translate_cover : GenericPointTranslateCover := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, hOffset, typeFamily, hValid, hWAt, hdSpec, hmax⟩ := GenericPointTranslateCover.exists_limit_of_approx G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := SpecialisationsClosedUnderSubAdd.exists_compositum_injective k E K L
  let Z : G.RationalPoint2 K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨basePoint, z, hz, hzSpec⟩ := importedLogForms.RationalPoint2.exists_normalized_rep hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have hPointSpec : ω.InChart2 basePoint ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have hAdjoinTop17 : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, basePoint, ζ, hPointSpec, hAdjoinTop17, ?_⟩
  intro q hq
  obtain ⟨chartPoly, hChartDeg, hChartSpec⟩ := exists_homogeneous_chart_extension q basePoint q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X basePoint * chartPoly with hQDef
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E basePoint).mul hChartDeg
  have hChartOne : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y basePoint = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [hQDef, map_mul, aeval_X, hy, one_mul, hChartSpec R y hy]
  have hChartZero : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y basePoint = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [hQDef, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y basePoint ≠ 0 →
      aeval y Q = y basePoint ^ (1 + q.totalDegree) * aeval ((y basePoint)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← hChartOne _ (by simp [hy]), SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [hChartOne z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have hSpecialisesSelf : W.Specialises2 E W := fun _ _ _ h => h
  have pairedRowProduct : ∀ (p : G.RationalPoint2 E) (x : Fin (r + 1) → E), P.Specialises2 E p → p.Has2 x →
      ∃ (s : G.RationalPoint2 E) (c : Fin (r + 1) → E) (j : Fin G.n), W.Specialises2 E s ∧ s.Has2 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let mappedPoint := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.specialises_sub_map hρ i i' hi (GenericPointTranslateCover.specialises_map_base_change2 G hρ (L := L) hPp) hSpecialisesSelf
    obtain ⟨b, δ, x', hxSpec, hx', hBound, hxc, -⟩ := S.local_model_log_estimate hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (mappedPoint - W)).Has2 typeFamily := by
      rw [sub_sub_cancel]; exact hWAt
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ hxSpec hBound).trans (hdSpec.trans (GenericPointTranslateCover.trdeg_sub_le_of_normalized G hρ hx' p hsub hValid.2.1))
    have S' := S.reverse_of_trdeg_le hxSpec hx' hBound.2.1 hxc.2.1 ht
    have hEvalQNe : aeval Z.1.rep Q ≠ 0 := GenericPointTranslateCover.homogeneous_ne_zero_of_same_point hzSpec (importedLogForms.RationalPoint2.has_rep Z) hQ hQz
    have hpW : aeval (mappedPoint - W).1.rep Q ≠ 0 := fun h0 => hEvalQNe (S' Q _ hQ h0)
    have hxL : mappedPoint.Has2 fun l => IsScalarTower.toAlgHom k E L (x l) := G.map_has_coords hρ _ hpx
    obtain ⟨j, hjMem, hjl⟩ := G.complete L mappedPoint W _ _ hxL hWAt
    have hSound := G.sound L mappedPoint W _ _ hxL hWAt j hjMem hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) typeFamily) (G.law j l)) Q ≠ 0 :=
      GenericPointTranslateCover.homogeneous_ne_zero_of_same_point (importedLogForms.RationalPoint2.has_rep _) hSound hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have hTowerAux4 : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, GenericPointTranslateCover.aeval_partial_left_tower]
    have hT' : aeval typeFamily T ≠ 0 := by rw [hTowerAux4]; exact hT
    let A := (aeval typeFamily : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let familyEntry : Fin (r + 1) → A := fun l => ⟨typeFamily l, X l, aeval_X typeFamily l⟩
    have hAevalEntry : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval familyEntry p : A) : L) = aeval typeFamily p := fun p =>
      (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 A.val familyEntry p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval typeFamily : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have hAevalNe : aeval familyEntry T ≠ 0 := fun h0 => hT' (by rw [← hAevalEntry, h0]; rfl)
    obtain ⟨φ, hφ⟩ := GenericPointTranslateCover.exists_algHom_apply_ne_zero (E := E) hAevalNe
    let c : Fin (r + 1) → E := fun l => φ (familyEntry l)
    have hPhiAeval : φ (aeval familyEntry T) = aeval c T := (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 φ familyEntry T).symm
    have hRhoVanish : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval familyEntry (ρ i) = 0 := Subtype.val_injective
        ((SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (A.val.restrictScalars k) familyEntry (ρ i)).symm.trans (hValid.2.2 i))
      have h2 := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (φ.restrictScalars k) familyEntry (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c hOffset = 1 := by
      have : familyEntry hOffset = 1 := Subtype.ext hValid.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := ω) hρ hRhoVanish ⟨hOffset, hValid.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.Specialises2 E s :=
      importedLogForms.RationalPoint2.specialises_of_common_coordinates (A.val) Subtype.val_injective φ familyEntry hWAt hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := hTowerAux4 (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← hPhiAeval]
    exact hφ
  obtain ⟨coverList, hCoverSpec, hcov⟩ := GenericPointTranslateCover.exists_embedInterval_eq G hρ hP (fun s => W.Specialises2 E s) Q hQ (by omega) pairedRowProduct
  refine ⟨coverList.length, fun j => (coverList.get j).1, fun j => ((coverList.get j).2 basePoint)⁻¹ • (coverList.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, hSpecialises, hNotVanish5⟩ := hCoverSpec _ (List.get_mem coverList j)
    have hy0 : (coverList.get j).2 basePoint ≠ 0 := fun h0 => hNotVanish5 (hChartZero _ h0)
    have hx1 : (((coverList.get j).2 basePoint)⁻¹ • (coverList.get j).2) basePoint = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have hSmulSpec := hSpecialises.smul (inv_ne_zero hy0)
    refine ⟨hSmulSpec, ?_, ?_⟩
    · have hSelfSpec : P.Specialises2 E P := fun _ _ _ h => h
      have hSubMap := G.specialises_sub_map hρ i i' hi hSelfSpec (GenericPointTranslateCover.specialises_map_base_change2 G hρ (L := K) hWs)
      have hImage := (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hzSpec hSmulSpec hz.2.1 hx1).1 hSubMap
      intro q' hq'
      apply hImage
      have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at hNotVanish5
      exact right_ne_zero_of_mul hNotVanish5
  · intro O hE hint
    obtain ⟨t, ht, hIntegral, hCover⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, hNotVanish5⟩ := hCoverSpec _ ht
    have hy0 : (coverList.get j).2 basePoint ≠ 0 := fun h0 => hNotVanish5 (hChartZero _ h0)
    have hEvalQEq : aeval (coverList.get j).2 Q = (coverList.get j).2 basePoint * aeval (coverList.get j).2 chartPoly := by
      rw [hQDef, map_mul, aeval_X]
    have ha0 : aeval (coverList.get j).2 chartPoly ≠ 0 := fun h0 => hNotVanish5 (by rw [hEvalQEq, h0, mul_zero])
    have hinv : ((coverList.get j).2 basePoint)⁻¹ ∈ O := by
      have : ((coverList.get j).2 basePoint)⁻¹ = aeval (coverList.get j).2 chartPoly * (aeval (coverList.get j).2 Q)⁻¹ := by
        rw [hEvalQEq, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (GenericPointTranslateCover.aeval_mem_valuation_subring4 O hE hIntegral chartPoly) hCover
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (hIntegral l)
    · have h := hQs _ hy0
      have : (aeval (((coverList.get j).2 basePoint)⁻¹ • (coverList.get j).2) q)⁻¹ =
          (coverList.get j).2 basePoint ^ (1 + q.totalDegree) * (aeval (coverList.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (hIntegral basePoint) _) hCover

end ArithmeticResults.LogCotangent2
