/- Reading edition
Combines deduction compatibility lemmas with a half-plane zero-free hypothesis for
Dedekind zeta functions and layered Frobenius correlation bounds to derive internal ERH,
extended Riemann, and Artin holomorphy variants.
-/

import P.Zeta.A.ArtinConjecturesFromInputs
import P.Zeta.G.GroupInputBundle
import P.Analytic.Z.ZetaCharacterCompatibility

namespace ZetaTheory.Classical

theorem internal_erh_of_zero_free (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH :=
  internal_erh_of_inputs Deduction2.Compatibility.base_analytic_result hERHInput

theorem extended_riemann_of_zero_free (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf) : artinRiemannFactoredStatement :=
  extended_riemann_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.base_analytic_result Deduction2.Compatibility.exists_character_of_extension hERHInput

theorem artin_holomorphy_dedekind_of_bound (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinMeromorphyStatement :=
  artinMeromorphy_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.base_analytic_result Deduction2.Compatibility.exists_character_of_extension hERHInput hQ

theorem artin_holomorphy_variant_of_bound (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinRiemannHypothesis :=
  artinRH_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.base_analytic_result Deduction2.Compatibility.exists_character_of_extension hERHInput hQ

theorem artin_holomorphy_of_bound (hERHInput : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinHolomorphyStatement :=
  artinHolomorphy_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.base_analytic_result Deduction2.Compatibility.exists_character_of_extension hERHInput hQ

end ZetaTheory.Classical
