/- Reading edition
Proves the chart localization properties for compact complex manifolds, such as
holomorphic transition maps and identity pullbacks at chart centers, from the base
hypothesis bundle.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.O.OrientedChartTransitions
set_option autoImplicit false

namespace ProjectiveVarieties2.OperatorModel
open OrientedChartTransitions

theorem holomorphicChartLaws_of_laws : BaseLaws2 → HolomorphicChartLaws := by
  intro L n Z
  have m := fun x : Z.M => mem_chart_source (E n) x
  have hToP : ∀ (c : ComplexChart n Z.M) x, x ∈ c.source → toP c (c x) = fderiv ℝ (chartAt (E n) x ∘ c.symm) (c x) := fun c x h => by
    rw [toP, c.left_inv h]; rfl
  have hFromP : ∀ (c : ComplexChart n Z.M) x, x ∈ c.source → fromChartDeriv c (c x) = fderiv ℝ (c ∘ (chartAt (E n) x).symm) (chartAt (E n) x x) := fun c x h => by
    rw [fromChartDeriv, c.left_inv h]; rfl
  have tg : ∀ (c : ComplexChart n Z.M) y, y ∈ c.target → ∃ x, x ∈ c.source ∧ c x = y := fun c y h => ⟨c.symm y, c.map_target h, c.right_inv h⟩
  have hRChart : ∀ c : ComplexChart n Z.M, IsOrientedSmoothChart c → ∀ x₀ x, x ∈ c.source → x ∈ (chartAt (E n) x₀).source → R c (chartAt (E n) x₀) x := fun c h x₀ x p q => h x₀ x ⟨p, q⟩
  have nn : ∀ A : E n →L[ℝ] E n, isComplexLinear A → 0 ≤ A.det := fun A h => by
    obtain ⟨k, ⟨G⟩⟩ := L.hOneLe11 n
    exact (sq_nonneg _).trans ((L.G2 n _ G).2.2.2.2.2 A h).2.1.ge
  refine ⟨fun c h => ⟨fun x₀ x p => ?_, fun y q => ?_⟩, fun x => ⟨(hToP _ x (m x)).trans (fderiv_chart_comp_symm (m x)), (hFromP _ x (m x)).trans (fderiv_chart_comp_symm (m x))⟩, fun c h y q => ?_,
    fun c c' h h' x p => ?_, fun c h x₀ x p => ?_, fun c h x₀ x p => ?_⟩
  · have h1 := regular_of_holomorphic_transition (a := c) (b := chartAt (E n) x₀) (L.hEstimate14 (E n) (E n)) (fun x p q => (h x₀ x ⟨p, q⟩).1) p.1 p.2
    have h2 := regular_of_holomorphic_transition (a := chartAt (E n) x₀) (b := c) (L.hEstimate14 (E n) (E n)) (fun x p q => (h x₀ x ⟨q, p⟩).2) p.2 p.1
    exact ⟨h1, h2, lt_of_le_of_ne (nn _ (complex_linear (h x₀ x p).1)) (right_ne_zero_of_mul_eq_one (det_mul_det_of_comp_eq_id (fderiv_transition_inv_comp p.1 p.2 h1 h2))).symm⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    rw [hToP c x p, hFromP c x p]
    exact ⟨complex_linear (h x x ⟨p, m x⟩).1, complex_linear (h x x ⟨p, m x⟩).2⟩
  · obtain ⟨x, p, rfl⟩ := tg c y q
    have r := hRChart c h x x p (m x)
    rw [hToP c x p, hFromP c x p]
    exact ⟨fderiv_transition_inv_comp (m x) p r.2.1 r.1, fderiv_transition_inv_comp p (m x) r.1 r.2.1, r.2.2⟩
  · have r := hRChart c h x x p.1 (m x)
    have r' := hRChart c' h' x x p.2 (m x)
    have s := r.trans (r'.symm p.2 (m x)) p.1 (m x) p.2
    rw [hToP c x p.1, hToP c' x p.2, hFromP c x p.1, hFromP c' x p.2]
    refine ⟨s.1, s.2.2, (contDiffAt_transition_comp _ p.1 p.2 s.1 r'.1).2, (contDiffAt_transition_comp c' (m x) p.1 r.2.1 s.1).2, fderiv_transition_inv_comp p.1 p.2 s.1 s.2.1, fun k k' => ?_⟩
    have d := (differentiableAt_transition_comp c' p.1 (m x) (k x x ⟨p.1, m x⟩).1 (k' x x ⟨p.2, m x⟩).2).1
    exact ⟨d, complex_linear d⟩
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    have r : R c' c x := ⟨r1, sym q p.1 r1 r2.ne', r2⟩
    exact (r.symm q p.1).trans (hRChart c' h' x₀ x q p.2) p.1 q p.2
  · obtain ⟨c', h', q, r1, r2⟩ := h x p.1
    exact ⟨(differentiableAt_transition_comp _ p.1 q r2 (h' x₀ x ⟨q, p.2⟩).1).1, (differentiableAt_transition_comp c p.2 q (h' x₀ x ⟨q, p.2⟩).2 r1).1⟩

end ProjectiveVarieties2.OperatorModel
