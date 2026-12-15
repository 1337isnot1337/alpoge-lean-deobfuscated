/- Reading edition
Proves existence of a nonzero rational differential with local nodal generators and
compatible chart ratios on a model from bundled prerequisites, defining chart weights via
the derivative of each plane equation.
-/

import P.Arithmetic.C.ChartSectionsAndNodalDifferentials

noncomputable section
namespace ArithmeticCore.Pipeline
open coordinateData.V Polynomial SmoothCurveData CategoryTheory AlgebraicGeometry KaehlerDifferential ChartDifferentials2

theorem nodal_differential_existence (h : HypGeometricConnectedness) : NodalDifferentialExistence := by
  intro K L _ _ _ _ _ _ m Q d k A S _ pos
  let w : GaussianRayAgreement K L m → L := fun c => d c.φ / c.val (derivative c.G)
  have good : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).toImportedCharts b, c.Good (wittForm A.ρ j) Q ∧ d c.φ ≠ 0 ∧ w c ≠ 0 ∧
      ∀ y, c.ring (wittForm A.ρ j) ≤ S.X.CoordPolynomial y → IsDenseUpToUnits (c.ring (wittForm A.ρ j)) (S.X.CoordPolynomial y) := fun j hj b c hc => by
    obtain ⟨e, g, -, i, u⟩ := (A.good j hj).chart2 b c hc
    have n : d c.φ ≠ 0 := fun z => u.1 (by simp [GaussianRayAgreement.chartRatio, z, pos.ne'])
    refine ⟨g, n, div_ne_zero n (h.transfer19 K L m Q _ c g).2.1, fun y le => ?_⟩
    have le' : (A.Δ j).ring (wittForm A.ρ j) b ≤ c.ring (wittForm A.ρ j) :=
      gen_le_iff.2 ⟨fun _ => algebraMap_mem_gen, Set.range_subset_iff.2 i⟩
    have hU := (S.chart2 j hj).2.1 b
    exact (local_ring_of_mem_chart hU ((hU.2.2.2 y).2 (le'.trans le))).mono le' le
  have cmp : ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).toImportedCharts b, ∀ j' ∈ A.J, ∀ b', ∀ c' ∈ (A.Δ j').toImportedCharts b', ∀ y,
      c.ring (wittForm A.ρ j) ≤ S.X.CoordPolynomial y → c'.ring (wittForm A.ρ j') ≤ S.X.CoordPolynomial y → IsSubringUnit (S.X.CoordPolynomial y) (w c / w c') :=
    fun j hj b c hc j' hj' b' c' hc' y le le' => by
      obtain ⟨g, n, z, l⟩ := good j hj b c hc
      obtain ⟨g', n', z', l'⟩ := good j' hj' b' c' hc'
      exact ⟨div_ne_zero z z', comparison_bound h.transfer19 h.localData20 g g' (l y le) (l' y le') d n',
        inv_div (w c) (w c') ▸ comparison_bound h.transfer19 h.localData20 g' g (l' y le') (l y le) d n⟩
  choose j hj b c hc O mem le chart2 using S.chartCover
  have on : ∀ y, ∀ z ∈ O y, (c y).ring (wittForm A.ρ (j y)) ≤ S.X.CoordPolynomial z := fun y z => ((chart2 y).2.2.2 z).1
  obtain ⟨f, -, hGeneric⟩ := on (genericPoint _) _ (mem _) (mem_gen_of_mem (.inl rfl))
  have ne : d (S.X.ι f) ≠ 0 := hGeneric ▸ (good _ (hj _) _ _ (hc _)).2.1
  have ex : ∀ y, ∃ e, IsNodalChart2 S.π (O y) (e • D _ _ f) ∧
      IsSubringUnit ((c y).ring (wittForm A.ρ (j y))) (d (S.X.ι f) * S.X.ι e / w (c y)) := fun y => by
    obtain ⟨g, n, -⟩ := good _ (hj y) _ _ (hc y)
    obtain ⟨⟨δ, h₁, h₂, u⟩, -⟩ := h.localData20 K L m Q _ _ g
    have u' := u ⟨_, mem_gen_of_mem (.inl rfl)⟩ rfl
    obtain ⟨hV, -, sup⟩ := S.chart2 _ (hj y)
    obtain ⟨e, e₁, e₂⟩ := exists_nodal_differential_on_chart S hV (chart2 y) ((le y).trans (by rw [sup]; cases b y <;> simp)) h₁ h₂ _
      (div_ne_zero_iff.1 u'.1).1 f ne
    refine ⟨e, e₁, ?_⟩
    convert isUnit_of_valuation_eq_one3 u' using 1
    rw [e₂]
    simp only [w]
    field_simp
  choose e nodal unit using ex
  have mat : S.IsChartCompatible (d (S.X.ι f)) e w := fun j' hj' b' c' hc' y le' => by
    convert mul_unit2 (is_subring_unit_mono (unit y) (on y y (mem y)))
      (cmp _ (hj y) _ _ (hc y) j' hj' b' c' hc' y (on y y (mem y)) le') using 1
    rw [div_mul_div_cancel₀ (good _ (hj y) _ _ (hc y)).2.2.1]
  refine ⟨D _ _ f, e, d (S.X.ι f), fun z => ne ?_, fun y => ⟨O y, e y, mem y, nodal y, fun z hz => ?_⟩, mat⟩
  · obtain ⟨l, l₁, l₂⟩ := nonempty_lift_int S
    rw [← l₂, z, ← zero_smul S.X.X.functionField (0 : Ω[S.X.X.functionField⁄Base S.π]), l₁, map_zero, zero_mul]
  · rw [← preimage_basic_open_iff_is_unit, map_div₀]
    convert mul_unit2 (is_subring_unit_mono (unit y) (on y z hz)) (isUnit_of_valuation_eq_one3 (mat _ (hj y) _ _ (hc y) z (on y z hz))) using 1
    have := (good _ (hj y) _ _ (hc y)).2.2.1
    field_simp

end ArithmeticCore.Pipeline
