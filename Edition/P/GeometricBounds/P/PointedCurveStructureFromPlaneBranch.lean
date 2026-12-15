/- Reading edition
Proves base-change invariance of normalized plane branches, aligns normalized and original
branches over characteristic-zero fields, builds a good-reduction-detecting standard
filtration over local domains, and derives the pointed curve structure.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.PlaneBranchPointedCurve
open Genus2 Genus2.LaurentFiltrations

private def laurentMap {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' y z := by ext; simp

private theorem laurentMap_apply3 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (y : R⸨X⸩) :
    laurentMap φ y = y.map φ := rfl

private theorem map_algebraMap_laurent {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (a : R) :
    (algebraMap R R⸨X⸩ a).map φ = algebraMap R' R'⸨X⸩ (φ a) := by
  rw [algebraMap_eq_single_zero, algebraMap_eq_single_zero]
  ext n
  simp [HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem laurent_map_id {R : Type} [CommRing R] (y : R⸨X⸩) : y.map (RingHom.id R) = y := by
  ext; simp

private theorem map_mulVec_laurent {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (X₀ : Fin 3 → R⸨X⸩) (i : Fin 3) :
    (((M.map (algebraMap R R⸨X⸩)) *ᵥ X₀) i).map φ =
      (((M.map φ).map (algebraMap R' R'⸨X⸩)) *ᵥ fun j => (X₀ j).map φ) i := by
  rw [← laurentMap_apply3]
  simp only [mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, laurentMap_apply3, map_algebraMap_laurent]

theorem isNormalizedPlaneBranch_map (cellData2 : LaurentBranchProperties) {δ : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {G : CoordDual R}
    {X : Fin 3 → R⸨X⸩} (h : IsNormalizedPlaneBranch δ G X) (φ : R →+* R') :
    IsNormalizedPlaneBranch δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hSmooth39, hc, h0, h1, ρ, hb⟩ := h
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro L _ σ x hx hd
    apply hSmooth39 L (σ.comp φ) x
    · rwa [eval₂_map] at hx
    · intro i
      have := hd i
      rwa [pderiv_map, eval₂_map] at this
  · rw [coeff_map, hc, map_one]
  · ext n
    simp [h0, HahnSeries.coeff_single]
  · ext n
    simp [h1, HahnSeries.coeff_one]
  · refine ⟨ρ.map φ, ?_⟩
    have := ((cellData2 δ R G hG).2 _ X ρ hb).2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp

private theorem map_smul_aeval_mulVec {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (M : Matrix (Fin 3) (Fin 3) R)
    (c : R) (G : CoordDual R) :
    map φ (C c * aeval (M.map C *ᵥ MvPolynomial.X) G) =
      C (φ c) * aeval ((M.map φ).map C *ᵥ MvPolynomial.X) (map φ G) := by
  rw [map_mul, map_C]
  congr 1
  rw [← bind₁, map_bind₁]
  change bind₁ _ _ = bind₁ _ _
  congr 2
  funext i
  simp [mulVec, dotProduct, map_sum]

private theorem mul_mulVec_mem_subalgebra {E : Type} [CommRing E] (A : Subalgebra E E⸨X⸩) (N : Matrix (Fin 3) (Fin 3) E)
    (v : Fin 3 → E⸨X⸩) (c : E⸨X⸩) (h : ∀ j, c * v j ∈ A) (i : Fin 3) :
    c * ((N.map (algebraMap E E⸨X⸩)) *ᵥ v) i ∈ A := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  exact A.sum_mem fun j _ => by rw [mul_left_comm]; exact A.mul_mem (A.algebraMap_mem _) (h j)

theorem exists_normalized_and_original_branch (cellData2 : LaurentBranchProperties) (position : LocalPlaneBranchNormalization) {δ : ℕ} {F : Type} [Field F]
    [CharZero F] (G : CoordDual F) (x : Fin 3 → F) (hG : G.IsHomogeneous δ) (hSmooth39 : DefinesSmoothPlaneCurve G) (hx : eval x G = 0)
    (hx0 : x ≠ 0) :
    ∃ (G₀ : CoordDual F) (X₀ X : Fin 3 → F⸨X⸩) (ρ : F⸨X⸩) (l : Fin 3 → F), IsNormalizedPlaneBranch δ G₀ X₀ ∧ IsLaurentParametrization2 G x X ρ ∧
      ∑ i, l i * x i = 0 ∧ ∑ i, l i • X i ≠ 0 ∧
      ∀ (E : Type) [Field E] (φ : F →+* E), regularSubalgebra3 (fun i => (X i).map φ) = regularSubalgebra3 (fun i => (X₀ i).map φ) ∧
        ∀ c : E⸨X⸩, (∀ i, c * (X₀ i).map φ ∈ regularSubalgebra3 (fun i => (X₀ i).map φ)) →
          ∀ i, c * (X i).map φ ∈ regularSubalgebra3 (fun i => (X₀ i).map φ) := by
  have hunit : ∃ i, IsUnit (x i) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    exact ⟨i, isUnit_iff_ne_zero.2 hi⟩
  have hFactorialUnit : IsUnit (((δ + 2).factorial : ℕ) : F) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))
  obtain ⟨M, c, X₀, hPositionData, hpos⟩ := position δ F G x hG hSmooth39 hx hunit hFactorialUnit
  have hG₀ := hpos.1
  obtain ⟨ρ₀, hb₀⟩ := hpos.2.2.2.2.2
  obtain ⟨-, ρ, hb⟩ := ((cellData2 δ F _ hG₀).2 _ X₀ ρ₀ hb₀).2.2.2.1 M c G rfl
  rw [hPositionData] at hb
  refine ⟨_, X₀, _, ρ, fun i => (M⁻¹ : GL (Fin 3) F).1 0 i, hpos, hb, ?_, ?_, ?_⟩
  · rw [← hPositionData]
    change ((M⁻¹ : GL (Fin 3) F).1 *ᵥ (M.1 *ᵥ ![0, 1, 0])) 0 = 0
    rw [mulVec_mulVec, Units.inv_mul, one_mulVec]
    simp
  · simp_rw [smul_eq_algebraMap_mul]
    change (((M⁻¹ : GL (Fin 3) F).1.map (algebraMap F F⸨X⸩)) *ᵥ (M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀)) 0 ≠ 0
    rw [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec,
      hpos.2.2.2.1]
    exact HahnSeries.single_ne_zero one_ne_zero
  · intro E _ φ
    have hX : (fun i => ((M.1.map (algebraMap F F⸨X⸩) *ᵥ X₀) i).map φ) =
        ((M.1.map φ).map (algebraMap E E⸨X⸩)) *ᵥ fun j => (X₀ j).map φ := funext (map_mulVec_laurent φ M.1 X₀)
    rw [hX]
    have hPhiData := isNormalizedPlaneBranch_map cellData2 hpos φ
    obtain ⟨hRhoMem, hMul⟩ := hPhiData.2.2.2.2.2
    rw [map_smul_aeval_mulVec] at hMul hPhiData
    have hM : (Matrix.GeneralLinearGroup.map φ M).1 = M.1.map φ := rfl
    have hc : ((Units.map (φ : F →* E) c : Eˣ) : E) = φ c := rfl
    have hMappedMul : C (φ c) * aeval ((M.1.map φ).map C *ᵥ MvPolynomial.X) (map φ G) =
        C ((Units.map (φ : F →* E) c : Eˣ) : E) *
          aeval ((Matrix.GeneralLinearGroup.map φ M).1.map C *ᵥ MvPolynomial.X) (map φ G) := by
      rw [hM, hc]
    have hreg := (((cellData2 δ E _ hPhiData.1).2 _ _ hRhoMem hMul).2.2.2.1 (Matrix.GeneralLinearGroup.map φ M)
      (Units.map (φ : F →* E) c) (map φ G) hMappedMul).1
    rw [hM] at hreg
    refine ⟨hreg, ?_⟩
    intro c' hc' i
    rw [map_mulVec_laurent φ M.1 X₀ i]
    exact mul_mulVec_mem_subalgebra (regularSubalgebra3 fun j => (X₀ j).map φ) (M.1.map φ) (fun j => (X₀ j).map φ) c' hc' i

theorem exists_filtration_detecting_good_red (cellData2 : LaurentBranchProperties) (planeModel : PlaneModel2) (planeEstimate : BranchNormalityAndDenominators)
    {δ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsLocalRing O] {G₀ : CoordDual O} {X₀ : Fin 3 → O⸨X⸩}
    (h : IsNormalizedPlaneBranch δ G₀ X₀) :
    ∃ D : SaturatedFiltration O (genus2 δ), D.IsStandard ∧ D.DetectsGeometricGoodReduction (fun _ : Unit => 1) ∧
      ∀ (R' : Type) [CommRing R'] [IsDomain R'] (φ : O →+* R'), (D.map φ).ring = regularSubalgebra3 fun i => (X₀ i).map φ := by
  obtain ⟨D, hD, hModel29⟩ := planeModel δ O G₀ X₀ h
  refine ⟨D, hD, ?_, hModel29⟩
  intro L _ _ ρ
  rw [hModel29 L ρ]
  simp only [map_one, ne_eq, one_ne_zero, not_false_eq_true, exists_const, true_iff]
  exact (planeEstimate δ L _ _ (isNormalizedPlaneBranch_map cellData2 h ρ)).1 ‹_›

theorem isPointedCurve_of_normalized_branch (cells : CellDecomposition) (cellData2 : LaurentBranchProperties) (planeModel : PlaneModel2)
    (planeEstimate : BranchNormalityAndDenominators) (smoothness : SmoothnessOfNormalFiltration) {δ : ℕ} (hδ : 3 ≤ δ) {F : Type} [Field F] [CharZero F]
    {G₀ : CoordDual F} {X₀ : Fin 3 → F⸨X⸩} (h : IsNormalizedPlaneBranch δ G₀ X₀) : IsPointedCurve2 (genus2 δ) (regularSubalgebra3 X₀) := by
  obtain ⟨D, hD, hdisc, hModel29⟩ := exists_filtration_detecting_good_red cellData2 planeModel planeEstimate h
  have hMapId : D.map (RingHom.id F) = D := by
    cases D
    simp only [SaturatedFiltration.map, laurent_map_id]
  have hRingEq : D.ring = regularSubalgebra3 X₀ := by
    have := hModel29 F (RingHom.id F)
    simpa only [hMapId, laurent_map_id] using this
  have hg : 0 < genus2 δ := by
    unfold genus2
    exact Nat.choose_pos (by omega)
  have hSmallUnit : IsUnit (small (genus2 δ) : F) := by
    unfold small
    exact isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne')
  have hSmooth39 := smoothness F (genus2 δ) D hg hSmallUnit hD hdisc
  rw [hRingEq] at hSmooth39
  obtain ⟨hMinimal, hVectorSpec, -⟩ := (cells.order_zero_constant_coeff.hMinimalVectors F (genus2 δ) (regularSubalgebra3 X₀)).2 D hD hRingEq
  exact ⟨hSmooth39, hMinimal, hVectorSpec⟩

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.PlaneBranchPointedCurve
