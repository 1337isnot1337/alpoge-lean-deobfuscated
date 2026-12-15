/- Reading edition
Proves that the real logarithm of a product of three natural numbers is nonnegative by
rewriting the product as a single natural cast.
-/

module

public import P.Auxiliary.S.SectionDegreeAndReductionEstimates
public import P.Auxiliary.J.JointJetDegreeLowerBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates.BoxEstimates
open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel

theorem log_nat_triple_product_nonneg (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end ZeroEstimates.BoxEstimates
