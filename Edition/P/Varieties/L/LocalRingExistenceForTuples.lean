/- Reading edition
Proves that every nonzero coordinate tuple has a local ring at each valuation over the
base field, by choosing a coordinate of maximal valuation and taking the ring of
homogeneous fractions.
-/

import P.Varieties.H.HeightIngredientInterfaces
import P.Varieties.H.HomogeneousFractionsLocalRing

noncomputable section

open MvPolynomial SmoothHypersurfaces2 ProjectiveVarieties2.GeneralTypeCase2

namespace ProjectiveVarieties2.G

open halfSupportIntegral in
theorem local_ring_exists : GeometricInputs → LocalRingExists := by
  intro _ N K R _ _ _ x O x0 o
  obtain ⟨l₀, n0, hTop⟩ := top O x0
  obtain ⟨B, h, d, k⟩ := ring (K := K) o n0 hTop
  refine ⟨B, Set.ext fun a => (h a).trans ⟨?_, ?_⟩, d, ⟨l₀, n0, fun j => (div_mem_iff_valuation_le3 n0).2 (hTop j)⟩, fun l n =>
    ⟨fun q => (k l (valuation_eq_max_of_ratios_mem hTop n q)).1, fun B' d' q => (k l (valuation_eq_max_of_ratios_mem hTop n fun j => (d' _ (q j)).1)).2 B' (fun a m => (d' a m).2) q⟩⟩
  · rintro ⟨f, g, m, a, b, e, r⟩
    exact ⟨f, g, m, l₀, a, b, n0, fun j => (div_mem_iff_valuation_le3 n0).2 (hTop j), (valuation_div_eq_one_iff (pow_ne_zero _ n0)).2 e, r⟩
  · rintro ⟨f, g, m, l, a, b, n, q, e, r⟩
    exact ⟨f, g, m, a, b, ((valuation_div_eq_one_iff (pow_ne_zero _ n)).1 e).trans (by rw [map_pow, map_pow, valuation_eq_max_of_ratios_mem hTop n q]), r⟩

end ProjectiveVarieties2.G
