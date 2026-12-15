import RationalAbc.Auxiliary.Divisibility
import RationalAbc.Membership.Weights
import RationalAbc.UniformTransfer.Descent

/-!
# Monotonicity of weight spaces

Weight spaces grow with the bound (`weightAtMost_mono`). A product of
polynomials of weight at most x and at most y, for the same weights, has
weight at most x + y (`mul_weightAtMost_le`). Each stage of the null
filtration is the previous stage plus the stage increment
(`null_succ_eq_sup_stage`).
-/

open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support RationalAbcReading.WeightedPoint
open RationalAbcReading.Membership

noncomputable section

namespace RationalAbcReading.UniformTransfer

section Degree
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ} {ω : L → ℝ} {x y : ℝ}
  {S S' S'' Z : Submodule K (WittCoordinatePolynomial K dep)}
-- Project 11 · P.M42359 · lines 16–17
theorem weightAtMost_mono (h : x ≤ y) : weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

-- Project 11 · P.M42359 · lines 19–20
theorem mul_weightAtMost_le : weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_weightAtMost h h'

end Degree
section Unfolding
variable {ι κ φ : Type} {p : ℕ} [Fact p.Prime] {n k : ℕ}
  {r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
  {U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n}
-- Project 11 · P.M42359 · lines 67–70
theorem null_succ_eq_sup_stage (j : ℕ) :
    nullFiltration p _ n k r τ γ U (j + 1) = nullFiltration p _ n k r τ γ U j ⊔
    Preliminary.newStage p n k r τ γ U j :=
  rfl

end Unfolding

end RationalAbcReading.UniformTransfer
