/- Reading edition
Expresses the Weierstrass ℘-function and its derivative on a scaled lattice through sums
over nonzero lattice cosets with inverse scaling powers two and three.
-/

module
public import P.Consequences.W.WeierstrassFunctionsOverLatticeCosetsPart2
public import P.Consequences.P.PeriodLatticeRescalingLawsPart2

@[expose] public section

namespace ArithmeticResults

private lemma wp_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.weierstrassP z = Q.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

private lemma deriv_wp_eq_of_lattice_eq {P Q : PeriodPair} (h : P.lattice = Q.lattice)
    (z : ℂ) : P.derivWeierstrassP z = Q.derivWeierstrassP z := by
  rw [PeriodPair.derivWeierstrassP, PeriodPair.derivWeierstrassP,
    ← (LinearEquiv.ofEq _ _ h).toEquiv.tsum_eq]
  rfl

theorem scaled_wp_and_deriv_coset_sums {L₁ L₂ L' : PeriodPair} {a : ℂ} (ha : a ≠ 0)
    (hL' : ∀ z, z ∈ L'.lattice ↔ a * z ∈ L₂.lattice) {s : Finset ℂ} (hs : NonzeroLatticeCosetRepresentatives L₁ L' s)
    (z : ℂ) :
    L₂.weierstrassP (a * z) = a⁻¹ ^ 2 *
        (L₁.weierstrassP z + ∑ t ∈ s, (L₁.weierstrassP (z - t) - L₁.weierstrassP t)) ∧
      L₂.derivWeierstrassP (a * z) =
        a⁻¹ ^ 3 * (L₁.derivWeierstrassP z + ∑ t ∈ s, L₁.derivWeierstrassP (z - t)) := by
  obtain ⟨L₀, hL0, -, -, hP⟩ := exists_rescaled_period_pair L₂ ha
  have hLatticeEq : L₀.lattice = L'.lattice := by
    ext w
    rw [hL0, hL']
  obtain ⟨h₁, h₂⟩ := hP z
  constructor
  · rw [← wp_eq_add_sum_coset_translates hs z, ← wp_eq_of_lattice_eq hLatticeEq, h₁, ← mul_assoc,
      ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]
  · rw [← wp_deriv_eq_add_sum_coset_translates hs z, ← deriv_wp_eq_of_lattice_eq hLatticeEq, h₂,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha, one_pow, one_mul]

end ArithmeticResults
