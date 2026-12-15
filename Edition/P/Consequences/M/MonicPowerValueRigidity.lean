/- Reading edition
Derives rigidity for monic integer polynomials of degree r ≥ 2 whose initial values are
rth powers by reducing to divisibility by a linear power.
-/

module
public import P.Consequences.P.PowerfulValuesAndPolynomialRigidity
public import P.Consequences.M.MonicSquarefreePolynomialDivisor
public import P.Consequences.P.PerfectPowerValuesAndDiscriminants

public section

namespace ArithmeticResults.HomogeneousMap

open Polynomial

private lemma monic_eq_linear_pow_of_dvd {f g : ℤ[X]} {r : ℕ} (hf : f.Monic) (hNatDegree10 : f.natDegree = r)
    (hg : g.Monic) (hg1 : g.natDegree = 1) (hfg : f ∣ g ^ r) :
    f = (X + C (g.coeff 0)) ^ r := by
  obtain ⟨q, hq⟩ := hfg
  have hqm : q.Monic := hf.of_mul_monic_left (hq ▸ hg.pow r)
  have hDegreeQZero : q.natDegree = 0 := by
    have := congr_arg natDegree hq
    rw [hg.natDegree_pow, hf.natDegree_mul hqm, hg1, hNatDegree10] at this
    omega
  rw [← hg.eq_X_add_C hg1, hq, eq_one_of_monic_natDegree_zero hqm hDegreeQZero, mul_one]

theorem derive_monic_power_rigidity : MonicPowerRigidityReduction := by
  intro G hG r hr f hf hNatDegree10 hFactorCondition
  obtain ⟨g, hg, hg1, hgd, hgf, hfg⟩ := exists_monic_divisor_discr_ne_zero f hf (by omega)
  rw [hNatDegree10] at hfg
  rcases hg1.eq_or_lt with h1 | h2
  · exact ⟨g.coeff 0, monic_eq_linear_pow_of_dvd hf hNatDegree10 hg h1.symm hfg⟩
  exfalso
  have hgr : g.natDegree ≤ r := hNatDegree10 ▸ natDegree_le_of_dvd hgf hf.ne_zero
  refine hG r g 1 hg.isPrimitive hg1 hgr hgd one_ne_zero (one_dvd _) fun i hi => ?_
  obtain ⟨y, hy⟩ := hFactorCondition i hi
  rw [one_mul, hg.leadingCoeff, one_mul]
  by_cases hfi : f.eval (i : ℤ) = 0
  · left
    have := eval_dvd (x := (i : ℤ)) hfg
    rw [hfi, zero_dvd_iff, eval_pow] at this
    exact pow_eq_zero_iff (by omega) |>.1 this
  · exact Or.inr (discr_condition_of_power_eval r f g _ y hg h2 hgd hNatDegree10 hgf hfg hy hfi)

end ArithmeticResults.HomogeneousMap
