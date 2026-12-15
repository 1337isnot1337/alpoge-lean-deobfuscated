import RationalAbc.WeightedPoint.Selection
import RationalAbc.WeightedPoint.Vanishing

/-!
# The radical bound from second-stage membership

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M03901.

Given the certificate and selection hypotheses, a small radical would
give a weighted point and a prime avoiding bc. Selection forces every
polynomial in the second space to vanish there. Membership puts the lift
of (Y(X + Y))^(2κ + 1) in that space. Its value is a nonzero power of bc.
Swapping the summands handles the other ordering.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.WeightedPoint

-- Project 11 · P.M03901 · lines 10–21
-- The zeroth coefficient of an integer Witt vector is its integer cast into K.
-- Checking the variables therefore identifies the two evaluation maps.
private theorem evalWitt_liftForm {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    evalWitt K (fun _ : ι => m + 1) (integerWittPoint p K z) (liftForm p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (evalWitt K (fun _ : ι => m + 1) (integerWittPoint p K z)).comp (liftForm p _ K) = aeval
      (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, liftForm, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [wittVariables, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (evalWitt_X (integerWittPoint p K z) _).trans (integerWittPoint_coeff_zero z l)
  exact DFunLike.congr_fun h f

-- Project 11 · P.M03901 · lines 23–83 · adapted
-- The first part of the proof is factored out as prime_avoiding_bc.
private theorem contradiction_of_ordered_triple (hPoly : PolynomialBounds) (hPoint : PointAndWeights) (hMember : SecondStageMembership)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N)
    (hG : DegreeBalance j r m D N)
    (hk : requiredSize r N κ ≤ k) (hB : 2 ≤ B) (hC : homogeneousCertificate r m D N κ)
    (hSelect : PrimeSelection terminalVanishing (VariableIndex r) (Fin 3) (FactorIndex r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hCoprime : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (hSmallRad : Real.log (naturalRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  obtain ⟨z, τ, p, hp, hza, hzb, hτ, hpAvoidsBC, hkp, hVanish⟩ :=
    prime_avoiding_bc hPoly hPoint hj hr hDN hG hk hB hSelect ha hab hCoprime hc hBc hSmallRad
  -- Membership puts the terminal polynomial in the second space. Apply hVanish there.
  have hTerminal := hMember p r m D N κ k τ hC hm hDN hk hkp hτ
  have hZero := hVanish _ hTerminal
  rw [evalWitt_liftForm] at hZero
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at hZero
  -- Both b and c survive reduction. Frobenius changes the sum into c^(p^m).
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hpAvoidsBC (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hpAvoidsBC (dvd_mul_of_dvd_right h _)
  have hbNonzero : ((b : ℤ) : PrimeFieldClosure p) ≠ 0 := mt
      (CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p _).1 hpb
  have hSumNonzero : ((a : ℤ) : PrimeFieldClosure p) ^ p ^ m +
      ((b : ℤ) : PrimeFieldClosure p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hbNonzero) hSumNonzero) hZero

-- Project 11 · P.M03901 · lines 85–92
-- P.M41697, line 115, packages the three inputs and the radical bound.
-- Exchange a and b if necessary. Their product and sum remain unchanged.
theorem radical_bound_of_membership :
    PolynomialBounds → PointAndWeights → SecondStageMembership →
      LogBoundFromCertificate homogeneousCertificate (PrimeSelection terminalVanishing) := by
  intro hPoly hPoint hMember j r m D N κ k B hj hr hm hDN hG hk hB hC hSelect a b c ha hb hCoprime hc hBc
  by_contra hFail
  have hSmallRad := not_lt.1 hFail
  rcases le_total a b with hab | hba
  · exact contradiction_of_ordered_triple hPoly hPoint hMember hj hr hm hDN hG hk hB hC hSelect ha hab hCoprime hc hBc hSmallRad
  · refine contradiction_of_ordered_triple hPoly hPoint hMember hj hr hm hDN hG hk hB hC hSelect hb hba hCoprime.symm (by omega) hBc ?_
    rwa [mul_comm b a]

-- Project 11 · P.M51623 · lines 28–29 · adapted
-- Supply both proved arithmetic inputs. Membership remains a hypothesis.
theorem radical_bound (member : SecondStageMembership) :
    LogBoundFromCertificate homogeneousCertificate (PrimeSelection terminalVanishing) :=
  radical_bound_of_membership polynomial_bounds point_and_weights member

end RationalAbcReading.WeightedPoint
