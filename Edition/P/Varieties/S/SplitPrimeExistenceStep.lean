/- Reading edition
Derives, from the good reduction inputs, that a homogeneous complete intersection over an
algebraically closed field with a zero point admits a good prime over its generated ideal.
-/

import P.Varieties.G.GoodReductionStepDecomposition
import P.Varieties.H.HomogeneousPrimesAtProjectivePoints
import P.Varieties.J.JacobianCriteriaUnderCoordinateChanges
set_option autoImplicit false

namespace ProjectiveVarieties2.F
open MvPolynomial
theorem localPrime_of_goodReduction : GoodReductionInputs → GoodPrimeExistence := fun o N c k J _ _ _ G x hI hCond hx => by
  obtain ⟨P, a, b, d, e, r, t, w⟩ := TranscendentalReduction.exists_homogeneous_local_prime hI (fun y hyMem hy => by
    obtain ⟨ι, κ, h, h1, h2⟩ := hCond k (RingHom.id k) y ⟨hyMem, hy⟩
    rw [eval₂_mul] at h2
    obtain ⟨P, p, q⟩ := o.hCramerAux N c k (G ∘ ι) κ y (fun i => hy _ (Ideal.subset_span ⟨ι i, rfl⟩)) (right_ne_zero_of_mul h2)
    exact ⟨P, p, fun f => (q f).trans ⟨fun ⟨g, u, v⟩ => ⟨g, u, Ideal.span_mono (Set.range_comp_subset_range ι G) v⟩,
      fun ⟨g, u, v⟩ => ⟨h * g, (map_mul (eval y) h g).trans_ne (mul_ne_zero (left_ne_zero_of_mul h2) u), by rw [mul_assoc]; exact JacobianTransfer.mul_mem_of_mul_generators_mem h1 v⟩⟩⟩) hx.1 hx.2
  exact ⟨P, a, b, d, e, r, t, fun l => ⟨(w l).1, (w l).2.1, fun f m _ => ⟨0, Ideal.mul_mem_left _ _ ((w l).2.2 f m)⟩⟩⟩
end ProjectiveVarieties2.F
