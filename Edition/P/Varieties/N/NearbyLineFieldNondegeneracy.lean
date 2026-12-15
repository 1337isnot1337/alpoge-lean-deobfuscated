/- Reading edition
Combines the projective geometry inputs with analyticity to show that the trace pairing
between line fields at a base parameter and nearby transported parameters stays nonzero.
-/

import P.Varieties.A.AnalyticConstructionHypotheses
import P.Varieties.T.TraceNonvanishingFamily
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces2
open Matrix hiding vec
namespace ProjectiveVarieties2.OperatorModel

theorem line_fields_nondegenerate_nearby_proof : ProjectiveGeometryInputs → analyticityHypothesis → lineFieldsNondegenerateNearby := by
  intro o pa σ J J' _ _ D ok p U G G' P hPSpec s O hs Φ sub hΦ mv
  refine TraceNonvanishingFamily.eventually_trace_ne_zero (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [pairing2] at h
    have hBNeZero : b ≠ 0 := by
      rintro rfl
      simp [pairing2] at h
    exact (((o.ConeTangentCriterion σ.N J (G s) a).2.2.2.1 a0).2.2 b hBNeZero).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (hPSpec.patch s (sub hs)).periodPoints2 ℂ (RingHom.id ℂ) x ((o.ConeTangentCriterion _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P hPSpec s (sub hs) x β
    refine ⟨fun i q => (P q.2).point2 (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.ConeTangentCriterion σ.N J (G s) _).2.2.2.1 ((o.ConeTangentCriterion _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.holomorphicCharts _ _ _ _ _ _ _ U G' hPSpec.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (hPSpec.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end ProjectiveVarieties2.OperatorModel
