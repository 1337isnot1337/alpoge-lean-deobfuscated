/- Reading edition
Combines a polynomial combination system at a point with Gaussian ray agreement of charts
to derive a further compatibility statement, choosing a chart permutation and then
applying the first condition.
-/

import P.Varieties.P.ProjectiveIdealSaturationAndSmoothness
import P.Varieties.L.LocalJetVanishingAnalytic

set_option autoImplicit false

open MvPolynomial Topology SmoothHypersurfaces2

namespace ProjectiveVarieties2

theorem ray_agreement_of_combination_system : LocalAlgebraicityStatement → ComplexChart → AnalyticToAlgebraicDivision := by
  intro towerCombinationSystem chart N c G κ x f g y h0 h1 hy h2
  obtain ⟨σ, hσ, h3⟩ := chart N c G κ x h0 h1
  obtain ⟨hCombo, hSum⟩ := towerCombinationSystem N c ℂ G κ x h0 h1
  obtain ⟨h, n, m⟩ := hSum (gen G ⊔ Ideal.span {g}) f fun r => by
    obtain ⟨p, hp⟩ := WeierstrassDiv.exists_polynomial_approx_analyticAt hy (r + 1)
    obtain ⟨q, hq, hm⟩ := hCombo (f - g * p) (r + 1)
    obtain rfl := WeierstrassDiv.eq_zero_of_mem_span_sup_ker_pow hσ (h3.self_of_nhds.2.2 h0) (h3.mono fun _ u => ⟨u.1, u.2.1⟩) h2 hp hq hm
    rw [map_zero, sub_zero] at hm
    rw [← sub_add_cancel f (g * p)]
    exact add_mem (SetLike.le_def.1 (sup_le_sup le_sup_left (Ideal.pow_le_pow_right r.le_succ)) hm)
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self g))))
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 m
  obtain ⟨f', rfl⟩ := Ideal.mem_span_singleton'.1 hb
  exact ⟨h, f', n, by rwa [← e, add_sub_cancel_right]⟩

end ProjectiveVarieties2
