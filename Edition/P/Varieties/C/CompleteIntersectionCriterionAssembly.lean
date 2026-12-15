/- Reading edition
Combines the direction-inclusion hypothesis with the bundled arithmetic estimates to
derive a criterion for local complete intersection systems, using Witt-family points lying
on the generated ideal's zero locus.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.C.CanonicalCoordinateCriterion

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties2.E

theorem lci_criterion_of_estimates : DirectionsIncluded → ArithmeticToolkit → CanonicalFormCriterion := by
  intro o _ N d k J _ _ _ _ G _ n a b e hN hS
  have on : ∀ x, CoordinateFamily G x → On2 (gen G) (RingHom.id k) x := fun x hx => ((o.gen N k J G).1 k (RingHom.id k) x).1.2 hx
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, Interpolation5.isCanonical_of_pointwise o.gen o.hEvaluationTransfer hS hN hγ fun x x0 hx => ⟨(h x ⟨x0, hx⟩).1, fun ι κ μ l l' S S' => ?_⟩⟩
    refine (Segre.hEval5 (RingHom.id k) x γ (G ∘ ι) κ μ l l' S S').trans (sub_eq_zero.2 ?_)
    exact (h x ⟨x0, hx⟩).2 (fun i m => eval₂ (RingHom.id k) x (jacobianDerivation3 (G ∘ ι) κ (μ i) (X m)))
      (fun i j => Interpolation5.tangent_sum_eq_zero o.gen o.cramer o.hEvaluationTransfer hS hN (on x ⟨x0, hx⟩) ι κ (μ i) j) l l' S S'
  · rintro ⟨γ, h⟩
    exact ⟨γ, h.1, fun x hx => ⟨((o.hEvaluationTransfer N n a b e k J G γ hS hN h.1).1 h k _ x (on x hx)).1,
      fun w hw => Interpolation5.canonical_cross_relation o.gen h (on x hx) w hw⟩⟩

end ProjectiveVarieties2.E
