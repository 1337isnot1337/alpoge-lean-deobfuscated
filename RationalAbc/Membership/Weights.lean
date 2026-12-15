import RationalAbc.Membership.Basic

/-!
# Weight bounds for products

The weight of a monomial is additive on exponents. A product whose
factors have bounds γ and γ′ therefore has bound γ + γ′. Decreasing
the slot weights or increasing the allowed total preserves the bound.
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint

noncomputable section

namespace RationalAbcReading.Membership

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

-- Project 11 · P.M28137 · lines 55–58
theorem indexWeight_mono {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l) (a : WittMultiIndex dep) : indexWeight p ω a ≤ indexWeight p ω' a := by
  rw [indexWeight_sum_support, indexWeight_sum_support]
  exact Finset.sum_le_sum fun v _ =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _) (coordWeight_pos v).le) (Nat.cast_nonneg _)

variable {ω ω' : ι → ℝ} {γ γ' : ℝ} {Q R : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 101–104
theorem mul_mem_weightAtMost (h : Q ∈ weightAtMost p dep K ω γ) (h' : R ∈ weightAtMost p dep K ω γ') :
    Q * R ∈ weightAtMost p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_product ha
  exact (indexWeight_add ω b c).trans_le (add_le_add (mem_weightAtMost_iff.1 h b hb) (mem_weightAtMost_iff.1 h' c hc))

-- Project 11 · P.M67784 · lines 13–14
theorem relax_weight_bound (hω : ∀ l, ω l ≤ ω' l) (hγ : γ ≤ γ') (h : Q ∈ weightAtMost p dep K ω' γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  mem_weightAtMost_iff.2 fun a ha => ((indexWeight_mono hω a).trans (mem_weightAtMost_iff.1 h a ha)).trans hγ

-- Project 11 · P.M67784 · lines 22–23
omit [Fact p.Prime] in
theorem exactWeight_implies_upper_bound (h : Q ∈ exactWeight p dep K ω γ) : Q ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).le

-- Project 11 · P.M67784 · lines 42–44
omit [Fact p.Prime] in
theorem constant_indexWeight (τ : ℝ) (a : WittMultiIndex dep) : indexWeight p (fun _ => τ) a = τ * indexWeight p 1 a := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

end RationalAbcReading.Membership
