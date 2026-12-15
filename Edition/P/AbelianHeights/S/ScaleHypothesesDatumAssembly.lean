/- Reading edition
Combines torus chart properties, derivation extension, Kähler bases from minors and chart
data existence to construct a patch datum satisfying the scale hypotheses.
-/

module
public import P.AbelianHeights.R.ReductionStepStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open ArithmeticCore.VarietyChartAndMorphismExistence TensorProduct SlotRelation

private theorem coe_coordinate_mul_inv_eq_div {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((coordRatioUnit B hy o a * (coordRatioUnit B hy o c)⁻¹ : (ratioAlgebra B y)ˣ) : ratioAlgebra B y)) : K) =
      y a / y c := by
  simp [coordRatioUnit, div_mul_div_cancel₀ (hy o)]

theorem scaleDatumReduction_holds : scaleDatumReduction := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π hData
  obtain ⟨hinj, -, hChartProp, hCoordProp, -⟩ := hData
  have hy := F.genericCoord_ne_zero
  have : Nonempty F.Source2 := ⟨F.origin⟩
  obtain ⟨hBasis, hadj, hCoordSpec⟩ := hc B K F.Source2 F.coord hy F.origin
  obtain ⟨e, he, hERepr⟩ := hb B K F.Source2 F.Target5 g F.coord π.polynomial2 π.base hy
    π.minorUnit (hf B K F.Source2 F.Target5 g F.coord π.polynomial2 F.origin hy
      (π.faithful F.origin))
  have hReprD : ∀ c a b, e.repr (KaehlerDifferential.D B (ratioAlgebra B F.coord)
      ((coordRatioUnit B hy F.origin a * (coordRatioUnit B hy F.origin c)⁻¹ : (ratioAlgebra B F.coord)ˣ) :
        ratioAlgebra B F.coord)) b ∈ chartRing2 B (coordRatioUnit B hy F.origin) c := by
    intro c a b
    rw [hBasis]
    obtain ⟨u, hu⟩ : IsUnit (firstOrScalar (π.polynomial2.minor π.base) b) := by
      unfold firstOrScalar
      split_ifs
      exacts [isUnit_one, π.minorUnit]
    have hmem : (((coordRatioUnit B hy F.origin a * (coordRatioUnit B hy F.origin c)⁻¹ :
        (ratioAlgebra B F.coord)ˣ) : ratioAlgebra B F.coord) : K) ∈ chart2 B F.coord c := by
      rw [coe_coordinate_mul_inv_eq_div]
      exact coord_div_coord_mem_chart F.coord a c
    have hMemB := π.polynomial2.field_mem_chart2 hy π.base b hmem
    rw [← he, ← hu] at hMemB
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) hMemB
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → ratioAlgebra B F.coord),
      (∀ i, u i ∈ chartRing2 B (coordRatioUnit B hy F.origin) c ∧
        v i ∈ chartRing2 B (coordRatioUnit B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (ratioAlgebra B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := hERepr c a
    exact ⟨m, u, v, fun i => ⟨(hBasis c _).2 (huv i).1, (hBasis c _).2 (huv i).2⟩, h⟩
  let : Algebra (ratioAlgebra B F.coord) (T ⊗[B] ratioAlgebra B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, hDeriv, -, hDiffSpec⟩ := hd B (ratioAlgebra B F.coord) T
    (T ⊗[B] ratioAlgebra B F.coord) F.Source2 g F.order (F.order + 2)
    (baseChangeRelationIdeal B T F.coord) (coordRatioUnit B hy F.origin) (chartUnit F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => hCoordSpec c (π.smooth c)) hReprD hsum hinj hChartProp (hCoordProp 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, hDeriv, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [hDiffSpec]
    exact he v i

end ArithmeticCore.AbelianHeights2.LogChartPatching
