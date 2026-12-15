/- Reading edition
Extracts from the prime selection bundle the data needed to establish the half support
integral property for transported families of manifold models and forms.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.F.FamilyChartDeformation

namespace ProjectiveVarieties2.OperatorModel

theorem family_deformation_properties : ChartAnalysisLaws → familyDeformationProperties := by
  intro C n Z₀ B _ _ _ O Z Φ μ 𝓢 m t
  obtain ⟨a1, -, -, -, hCost, -⟩ := C.D1 n Z₀
  obtain ⟨hScaledN, -, hFirstCard, hConstCost, -⟩ := C.D1 n (Z t)
  refine ⟨fun z => hCost _ fun x hx => ?_, fun v z => ?_, fun a v w z => ?_⟩
  · obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    obtain ⟨hLeft, hRight, -⟩ := hConstCost (c t) _ (hScaledN _ (L.holomorphic t)).1 (hScaledN _ ((Z t).holomorphic z)).1 (Φ t x) ⟨(FamilyChartDeformation.mem_source_and_apply L t h1 h2).1, (FamilyChartDeformation.mem_pullbackChart_source_iff _ _ _).1 hx⟩
    exact ⟨c₀, (a1 _ L.baseHolomorphic).1, h1, FamilyChartDeformation.pulled_chart_compat L t h1 h2 hLeft hRight⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    exact ⟨c t, FamilyChartDeformation.exists_canTransfer L t h1 h2 v⟩
  · obtain ⟨x, rfl⟩ := (Φ t).surjective z
    obtain ⟨D, c₀, c, φ, L, h1, h2⟩ := m.loc x t t.2
    have p := (c t).map_source (FamilyChartDeformation.mem_source_and_apply L t h1 h2).1
    exact FamilyChartDeformation.lowerPart_linear L t h1 h2 ((hScaledN _ (L.holomorphic t)).2 _ p).1 (hFirstCard _ (hScaledN _ (L.holomorphic t)).1 _ p).1 a v w

end ProjectiveVarieties2.OperatorModel
