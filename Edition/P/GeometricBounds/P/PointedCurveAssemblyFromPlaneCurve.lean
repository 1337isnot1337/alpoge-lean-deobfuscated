/- Reading edition
Combines cell decomposition, local branch normalization, plane models, branch normality,
filtration smoothness, and good reduction to assemble the pointed curve structure
associated with a rational point on a smooth plane curve.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework
import P.GeometricBounds.P.PointedCurveStructureFromPlaneBranch
import P.GeometricBounds.L.LeadingScaledLaurentAutoExtension
import P.GeometricBounds.C.ConsecutivePolesAndBranchCoordinates
import P.GeometricBounds.G.GoodReductionFromUnitDiscriminant

noncomputable section

open NumberField MvPolynomial Matrix
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2 Genus2.LaurentFiltrations PlaneBranchPointedCurve LaurentAutomorphismExtension ConsecutivePoleGenerators UnitDiscriminantGoodReduction

private theorem hahnSeries_map_id {F : Type} [Field F] (y : F⸨X⸩) : y.map (RingHom.id F) = y := by
  ext n
  rfl

private theorem isMonicPole_of_order_leadingCoeff {E : Type} [Field E] {k : ℕ} {y : E⸨X⸩} (ho : y.order = -(k : ℤ))
    (hl : y.leadingCoeff = 1) : IsMonicPole k y := by
  have hy : y ≠ 0 := by
    intro h
    simp [h] at hl
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rwa [ho])⟩
  rw [← ho, ← hl, HahnSeries.leadingCoeff_eq]

theorem pointed_curve_from_plane_curve : PointedCurveAssemblyReduction := by
  intro cells cellData2 position planeModel planeEstimate gradedData hGoodReduction δ Δ hδ hΔ F _ _ G x hG hEvalSmul hx hx0
  obtain ⟨G₀, X₀, X, ρ, l, hpos, hX, hl, hlSpec, hreg⟩ :=
    exists_normalized_and_original_branch cellData2 position G x hG hEvalSmul hx hx0
  have hLawEq : regularSubalgebra3 X = regularSubalgebra3 X₀ := by
    simpa only [hahnSeries_map_id] using (hreg F (RingHom.id F)).1
  have hA : IsPointedCurve2 (genus2 δ) (regularSubalgebra3 X) := by
    rw [hLawEq]
    exact isPointedCurve_of_normalized_branch cells cellData2 planeModel planeEstimate gradedData hδ hpos
  have hg : 0 < genus2 δ := Nat.choose_pos (by omega)
  refine ⟨X, ρ, hX, hA, fun w a hw ha hValContent => good_reduction_of_unit_discriminant cellData2 position hGoodReduction
    (fun h => exists_filtration_detecting_good_red cellData2 planeModel planeEstimate h) hδ hΔ hG hEvalSmul hx hx0 hX w a hw ha hValContent, ?_⟩
  intro E _ _ v ι μ hι
  set φ : F →+* E := algebraMap F E with hφ
  obtain ⟨C, hStd, hCe, hCAux⟩ := (cells.order_zero_constant_coeff.hMinimalVectors F (genus2 δ) (regularSubalgebra3 X)).1 hA.2.1 hA.2.2
  obtain ⟨μ', Φ, hμ', hΦ, hMuSpec⟩ := exists_leadingScaledAuto_extending cells C hStd hCe hCAux v ι μ hι
  set mappedX : Fin 3 → E⸨X⸩ := fun i => (X i).map φ with hXE
  have hMapSpec5 : IsLaurentParametrization2 (map φ G) (φ ∘ x) mappedX (ρ.map φ) := ((cellData2 δ F G hG).2 x X ρ hX).2.1 E φ
  obtain ⟨hRingEq, ρ', hStrictBound, hRhoSpec⟩ := ((cellData2 δ E (map φ G) (hG.map φ)).2 (φ ∘ x) mappedX (ρ.map φ) hMapSpec5).2.2.1 μ' Φ hΦ
  obtain ⟨D, hDSpec, -, hDAux⟩ := exists_filtration_detecting_good_red cellData2 planeModel planeEstimate hpos
  have hDF : D.ring = regularSubalgebra3 X₀ := by
    have hMapId : D.map (RingHom.id F) = D := by
      cases D
      simp only [SaturatedFiltration.map, hahnSeries_map_id]
    simpa only [hMapId, hahnSeries_map_id] using hDAux F (RingHom.id F)
  have hLawMap : regularSubalgebra3 mappedX = regularSubalgebra3 (fun i => (X₀ i).map φ) := (hreg E φ).1
  have hDE : (D.map φ).ring = regularSubalgebra3 mappedX := by rw [hLawMap, hDAux E φ]
  have hmem : ∀ f ∈ regularSubalgebra3 X, f.map φ ∈ regularSubalgebra3 mappedX := by
    intro f hf
    rw [← hDE]
    exact ((cells.order_zero_constant_coeff.hReduce F (genus2 δ) D hDSpec).2.2.2.2.2.1 E φ).2.2.2.1 f (by rwa [hDF, ← hLawEq])
  have hSpanSub : ∀ y ∈ Submodule.span E (Set.range ι), y ∈ regularSubalgebra3 (Φ ∘ mappedX) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨f, rfl⟩ := h
      rw [hMuSpec f, ← hRingEq]
      exact Subalgebra.mem_map.2 ⟨_, hmem f.1 f.2, rfl⟩
    | zero => exact Subalgebra.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Subalgebra.add_mem _ h₁ h₂
    | smul a _ _ h =>
      exact smul_mem_laurent_subalgebra _ a h
  have hk : ∀ k ∈ Set.Icc (2 * genus2 δ) (4 * genus2 δ), ∃ y ∈ regularSubalgebra3 (Φ ∘ mappedX), IsMonicPole k y ∧
      SupportedIn {w | v w ≤ 1} y := by
    intro k hk
    obtain ⟨y, hy, ho, hl, hyProp⟩ := hι.2.2 k hk
    exact ⟨y, hSpanSub y hy, isMonicPole_of_order_leadingCoeff ho hl, hyProp⟩
  obtain ⟨y, hyr, hyOrd, hyv⟩ := hk (2 * genus2 δ) ⟨le_rfl, by omega⟩
  obtain ⟨z, hzr, hzOrd, hzVal⟩ := hk (2 * genus2 δ + 1) ⟨by omega, by omega⟩
  obtain ⟨C', hCSpec, -, hMoveBound⟩ := (cells.hNormalFormData E (genus2 δ) (D.map φ)
    μ' (((cells.order_zero_constant_coeff.hReduce F (genus2 δ) D hDSpec).2.2.2.2.2.1 E φ).1)).2.1 Φ hΦ
  have hRingEq2 : C'.ring = regularSubalgebra3 (Φ ∘ mappedX) := by rw [← hMoveBound.2, hDE, hRingEq]
  have hAux := isNormalizedPlaneBranch_map cellData2 hpos φ
  obtain ⟨c, hc0, hc⟩ := (planeEstimate δ E _ _ hAux).2
  have hScaledMem : ∀ j, Φ c * (Φ ∘ mappedX) j ∈ regularSubalgebra3 (Φ ∘ mappedX) := by
    intro j
    have h₁ := (hreg E φ).2 c hc j
    rw [← hLawMap] at h₁
    rw [Function.comp_apply, ← map_mul, ← hRingEq]
    exact Subalgebra.mem_map.2 ⟨_, h₁, rfl⟩
  have hMappedRel : ∑ i, φ (l i) * (φ ∘ x) i = 0 := by
    simp only [Function.comp_apply, ← map_mul, ← map_sum, hl, map_zero]
  have hWeightedSumNeZero : ∑ i, φ (l i) • (Φ ∘ mappedX) i ≠ 0 := by
    have h₁ : ∑ i, φ (l i) • mappedX i = (∑ i, l i • X i).map φ := by
      ext n
      simp [hXE, Fin.sum_univ_three, map_add, map_mul]
    have h₂ : ∑ i, φ (l i) • (Φ ∘ mappedX) i = Φ (∑ i, φ (l i) • mappedX i) := by
      simp only [Function.comp_apply, map_sum, algEquiv_smul]
    rw [h₂, h₁]
    intro h
    apply hlSpec
    have h' : (∑ i, l i • X i).map φ = 0 := (map_eq_zero_iff Φ Φ.injective).1 h
    ext n
    have h₃ : φ (∑ i, l i * (X i).coeff n) = 0 := by
      simpa [map_sum, map_mul] using congrArg (fun s => s.coeff n) h'
    simpa using (map_eq_zero φ).1 h₃
  obtain ⟨c', n, H, H', hc', hn4, hH, hHSpec, hPairingNeZero, heq⟩ := branch_coordinates_and_pole_ratio cells hg hStrictBound C'
    hCSpec hRingEq2 (fun i => φ (l i)) hMappedRel hWeightedSumNeZero (Φ c) ((map_ne_zero_iff Φ Φ.injective).2 hc0) hScaledMem y z hyr hzr hyOrd hzOrd
  refine ⟨Φ ∘ mappedX, ρ', c', y, z, n, H, H', hStrictBound, ?_, hyOrd, hzOrd, hyv, hzVal, hc', hn4, hH, hHSpec, hPairingNeZero, heq⟩
  rw [hRhoSpec, hμ']
  rfl

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
