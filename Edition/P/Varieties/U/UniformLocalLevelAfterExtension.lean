/- Reading edition
Proves that a form with coefficient height at most H has a bounded positive level D such
that after base change to any number field extension the local condition holds at every
valuation.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.B.BaseChangeOfIdealsAndModels

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ProjectiveVarieties2.E

theorem exists_bounded_extension_level : DirectionsIncluded → ArithmeticToolkit → CertificateDescentToModel → IntegralModelCertificates → ShallowRatioOverExtensions := by
  rintro o _ fs ⟨c, hc, h⟩
  refine ⟨c, hc, fun σ s N n d a b K _ _ F h1 h2 h3 H hH hF => ?_⟩
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨D, k, e', G, γ, Z, d0, d1, hN, hG, hg, hα, hAck, hFactLe, pc⟩ := h σ s N n d a b K F h1 h2 h3 φ H hH hF
  refine ⟨D, d0, d1, fun L _ _ _ O hO => ?_⟩
  obtain ⟨j, ι, hι, e1, e2, hRing⟩ := BaseChangeOfModels.ring φ O D hO
  obtain ⟨p1, p2⟩ := fs N n d a b k e' O ℂ _ ι Z (quarterMin j G) hι (fun t ht => hRing t (hAck t ht)) fun i => (hG i).map j
  rw [BaseChangeOfModels.mapFamily_comp, e1] at p1 p2
  obtain ⟨hTwoPow, γ₀, -, hGammaZero⟩ := p2 γ hN hFactLe
  exact ⟨BaseChangeOfModels.goodReduction_map_of_integral _ O F D (fun α => (hF α).1) hα hO, gen (quarterMin j G), BaseChangeOfModels.saturation_map_eq_defectIdeal o.components3 O _ _ j e2 G F hg,
    o.derivationData N _ O _ _ hTwoPow (p1 pc), e', γ₀, hGammaZero⟩

end ProjectiveVarieties2.E
