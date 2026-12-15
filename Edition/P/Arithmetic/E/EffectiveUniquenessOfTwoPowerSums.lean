/- Reading edition
Combines reciprocal parameter estimates and a four-term abc bound to establish uniqueness
of ordered two-power representations above an explicit computable exponent threshold.
-/

module
public import P.Arithmetic.T.TwoPowerSumUniquenessAssembly
public import P.Arithmetic.E.EventualTwoPowerSumUniqueness
public import P.Arithmetic.F.FermatCoprimeReduction
public import P.Arithmetic.F.FermatExponentBoundFromRadicals
public import P.Arithmetic.E.EqualPowerSumsGcdReduction
public import P.Arithmetic.N.NoVanishingSubsumForEqualPowerSums
public import P.Arithmetic.P.PrimitivePowerQuadrupleGcd
public import P.Arithmetic.N.NTermAbcExcludesEqualPowerSums
public import P.Arithmetic.E.EqualPowerSumsUniqueProof
public import P.Arithmetic.P.PowerSumThresholdPrimitiveRecursion

@[expose] public section

namespace ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2

open StatementData ArithmeticResults

theorem power_sum_unique_of_four_term_abc {K : ℕ → ℕ} {κ C : ℕ} (hK : naturalInequalityFamily K)
    (hN : NTermAbcBound 4 κ C) : TwoPowerSumsUniqueAbove (equalPowerSumThreshold (K 0) κ C) :=
  power_sum_unique_of_aux_bounds fermat_reduces_to_coprime_proof fermat_exponent_bound_of_radical equal_power_sums_gcd_reduction_proof
    no_vanishing_subsum_of_power_sums primitive_quadruple_gcd_one_proof n_term_abc_excludes_proof equal_power_sums_unique_proof hK hN

theorem exists_power_sum_unique_threshold {K : ℕ → ℕ} {κ C : ℕ} (hK : naturalInequalityFamily K)
    (hN : NTermAbcBound 4 κ C) : ArithmeticCore.ExplicitTowerInstances.EventualTwoPowerSumUniqueness :=
  ⟨_, power_sum_unique_of_four_term_abc hK hN⟩

theorem computable_power_sum_threshold :
    Computable fun p : ℕ × ℕ × ℕ => equalPowerSumThreshold p.1 p.2.1 p.2.2 :=
  power_sum_threshold_computable

end ArithmeticCore.ExplicitTowerInstances.ExplicitInequalities2
