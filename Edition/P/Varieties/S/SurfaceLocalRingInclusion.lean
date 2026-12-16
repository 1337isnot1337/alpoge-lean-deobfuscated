/- Reading edition
Combines local rings, charts, chart maximality, the strict Jacobian drop on surfaces and
the integrality criterion to prove local rings of surface models are nested.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.S.SurfaceValuationRingAnalysis
set_option autoImplicit false

namespace ProjectiveVarieties2.G
open SurfaceValuationAnalysis
theorem surface_local_ring_inclusion : GeometricInputs → LocalRingExists → ChartExists → ChartMaximal → SurfaceJacobianStrictDrop → ValuativeIntegralityCriterion → SurfaceLocalRingInclusion := by
  intro o hPowLeLam hClosedSmul cr hHeightBound hRationalPhase N r K R _ _ _ _ x x' ψ v v' G O hValCond
  obtain ⟨-, -, -, -, -, g⟩ := id v
  obtain ⟨-, -, -, -, -, g'⟩ := id v'
  obtain ⟨z, D, -, tb, du, -⟩ := id G
  have hRel : UniformBounds2.TranscendenceBasisWithDualDerivations z D := ⟨intermediateField_fg_of_adjoin_ratios2 g, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  have x0 := ne_zero_of_transcendental2 g (tb.1.transcendental 0)
  have hTrans := ne_zero_of_transcendental2 g' (tb.1.transcendental 0)
  obtain ⟨B, e, d, ⟨i, i0, hRatioMem⟩, h⟩ := hPowLeLam N K R x O x0 hValCond
  obtain ⟨B', e', -, ⟨l, hl, hIntegral⟩, h'⟩ := hPowLeLam N K R x' O hTrans hValCond
  have f := exists_fraction_representation g i0 ((h i i0).1 hRatioMem)
  have := rescaleUnit f
  have nm := (hClosedSmul N 2 K R x z D O v hRel hValCond).2
  rw [← e] at nm
  have key : ∀ j, x' j / x' l ∈ B := hRationalPhase N K R B O (fun j => x' j / x' l) d nm hIntegral fun U hU m j => by_contra fun n => by
    have hAlgMem (c : K) : algebraMap K R c ∈ U := (hU _ (B.algebraMap_mem c)).1
    obtain ⟨A, a, -, -, k⟩ := hPowLeLam N K R x U x0 hAlgMem
    obtain ⟨A', a', dA, -, k'⟩ := hPowLeLam N K R x' U hTrans hAlgMem
    have my := (k' l hl).1 m
    have nm' := (hClosedSmul N 2 K R x' z D U v' hRel hAlgMem).2
    rw [← a'] at nm'
    obtain ⟨⟨w, p, q, s⟩, t⟩ := exists_surface_model_chart o.dvr_of_transcendence_center hRel.fg tb hU dA f (exists_fraction_representation g' hl my) nm' (my j) n
    obtain ⟨⟨u, c, -⟩, -⟩ := hClosedSmul N 2 K R x z D U v hRel hAlgMem
    have le : A ≤ B := (k i i0).2 B hU ((h i i0).1 hRatioMem)
    have mu (j) : u j ∈ A := by
      have := c.1 j
      rwa [← a] at this
    have hwMem (j) : w j ∈ GeneralTypeCase2.Local2 K x' U := by
      rw [← a']
      exact s j
    exact (hHeightBound K R U z w u D hRel p q fun j => t _ (le (mu j))).not_ge (cr N 2 K R x z D U v hRel hAlgMem N r x' ψ u w G c hwMem)
  rw [← e, ← e']
  exact SetLike.coe_subset_coe.2 ((h' l hl).2 B d key)
end ProjectiveVarieties2.G
