/- Reading edition
Proves that for a monic polynomial W over a domain, f vanishes at every root of W in every
field extension exactly when f raised to the degree of W reduces to zero modulo W.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfacesPart2
public import P.Arithmetic.M.MonicRootVanishingAndNilpotence

@[expose] public section

namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open Polynomial

theorem monic_root_remainder_criterion : monicRootRemainderCriterion := by
  intro R _ _ W f hW
  refine ⟨MonicRootVanishing.pow_mod_monic_eq_zero_of_vanishing hW, fun h K _ _ ϑ hEval => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, hEval, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
