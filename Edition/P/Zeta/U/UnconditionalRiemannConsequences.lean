/- Reading edition
Obtains the internal and extended Riemann-type statements by feeding shared reduction
inputs into earlier conditional results, and records existence of local factors at every
prime.
-/

import P.Zeta.A.ArtinInflationAndRiemannInputs
import P.Zeta.G.GroupInputBundle
import P.Analytic.Z.ZetaCharacterCompatibility
import P.Zeta.L.LocalFactorExistence
import P.ZeroEstimates.F.FieldHypothesesAssembly

namespace ZetaTheory.Consequences

open NumberField IsDedekindDomain

theorem erhProof : internalERH :=
  internal_erh_of_inputs Deduction2.Compatibility.dedekind_zeta_functional_equation ZeroEstimates.main_statement_proof

theorem extended_riemann_variant_proof : artinRiemannFactoredStatement :=
  artin_factorization_of_inputs bundled_inputs_hold Deduction2.Compatibility.character_result Deduction2.Compatibility.dedekind_zeta_functional_equation Deduction2.Compatibility.exists_character_of_extension
    ZeroEstimates.main_statement_proof

theorem local_factor_exists (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(L/K) V) :
    ∀ v : HeightOneSpectrum (𝓞 K), ∃ P : ℂ → ℂ, IsEulerFactor2 ρ v P :=
  fun v => LocalFactors.exists_local_factor ρ v

end ZetaTheory.Consequences
