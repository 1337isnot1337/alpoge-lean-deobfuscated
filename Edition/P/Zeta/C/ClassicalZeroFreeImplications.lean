/- Reading edition
Assuming the Dedekind zero-free hypothesis
`ZeroEstimates.dedekindZeroFreeRightOfHalf`, derives `internalERH` from the
base analytic compatibility result. It also derives
`artinRiemannFactoredStatement` from the bundled inputs and the character
compatibility results. With an additional conditional layered Frobenius
correlation bound, it derives `artinMeromorphyStatement`,
`artinRiemannHypothesis`, and `artinHolomorphyStatement`. Warning:
`artin_meromorphy_of_zero_free_and_correlation_bounds` concludes meromorphy, not holomorphy.
`artin_riemann_hypothesis_of_zero_free_and_correlation_bounds` concludes the Riemann hypothesis statement,
not holomorphy.
-/

import P.Zeta.A.ArtinConjecturesFromInputs
import P.Zeta.G.GroupInputBundle
import P.Analytic.Z.ZetaCharacterCompatibility

namespace ZetaTheory.Classical

theorem internal_erh_of_zero_free (hDedekindZeroFreeRightOfHalf : ZeroEstimates.dedekindZeroFreeRightOfHalf) : internalERH :=
  internal_erh_of_inputs Deduction2.Compatibility.dedekind_zeta_functional_equation hDedekindZeroFreeRightOfHalf

theorem artin_riemann_factored_of_zero_free (hDedekindZeroFreeRightOfHalf : ZeroEstimates.dedekindZeroFreeRightOfHalf) : artinRiemannFactoredStatement :=
  artin_factorization_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hDedekindZeroFreeRightOfHalf

theorem artin_meromorphy_of_zero_free_and_correlation_bounds (hDedekindZeroFreeRightOfHalf : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinMeromorphyStatement :=
  artinMeromorphy_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hDedekindZeroFreeRightOfHalf hQ

theorem artin_riemann_hypothesis_of_zero_free_and_correlation_bounds (hDedekindZeroFreeRightOfHalf : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinRiemannHypothesis :=
  artinRH_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hDedekindZeroFreeRightOfHalf hQ

theorem artin_holomorphy_of_bound (hDedekindZeroFreeRightOfHalf : ZeroEstimates.dedekindZeroFreeRightOfHalf)
    (hQ : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (LogDerivDecomposition (ZeroEstimates.frobeniusShare L)) → layeredCorrelationBound (ZeroEstimates.frobeniusShare L)) :
    artinHolomorphyStatement :=
  artinHolomorphy_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension hDedekindZeroFreeRightOfHalf hQ

end ZetaTheory.Classical
