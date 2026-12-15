import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Products and powers in weight spaces

Index weights add under multiplication, so lower weight bounds add for
products (`mul_mem_weightAtLeast`) and both bounds scale for powers
(`pow_mem_weightAtMost`, `pow_mem_weightAtLeast`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ} {γ γ' : ℝ} {Q R : WittCoordinatePolynomial K dep}

-- Project 11 · P.M81211 · lines 55–57
omit [Fact p.Prime] in
theorem indexWeight_single (v : WittCoordIdx dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  rw [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

-- Project 11 · P.M28137 · lines 109–112
theorem mul_mem_weightAtLeast (h : Q ∈ weightAtLeast p dep K ω γ) (h' : R ∈ weightAtLeast p dep K ω γ') :
    Q * R ∈ weightAtLeast p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_product ha
  exact (add_le_add (mem_weightAtLeast_iff.1 h b hb) (mem_weightAtLeast_iff.1 h' c hc)).trans_eq
    (indexWeight_add ω b c).symm

-- Project 11 · P.M28137 · lines 122–125 · adapted
-- The only monomial of 1 is the zero index.
omit [Fact p.Prime] in
private theorem indexWeight_of_mem_support_one {a : WittMultiIndex dep}
    (ha : a ∈ (1 : WittCoordinatePolynomial K dep).support) : indexWeight p ω a = 0 := by
  rw [← C_1] at ha
  rw [Monomial.index_of_mem_C ha, Auxiliary.indexWeight_zero]

-- Project 11 · P.M28137 · lines 127–142
theorem pow_mem_weightAtMost (h : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) :
    Q ^ k ∈ weightAtMost p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightAtMost_iff.2 fun a ha => (indexWeight_of_mem_support_one ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih h

theorem pow_mem_weightAtLeast (h : Q ∈ weightAtLeast p dep K ω γ) (k : ℕ) :
    Q ^ k ∈ weightAtLeast p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightAtLeast_iff.2 fun a ha => (indexWeight_of_mem_support_one ha).ge
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtLeast ih h

end RationalAbcReading.UniformTransfer
