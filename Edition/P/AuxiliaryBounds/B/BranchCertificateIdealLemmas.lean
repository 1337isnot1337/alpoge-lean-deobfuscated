/- Reading edition
For branch certificates, shows differences of shifted unit lifts lie in the certificate
ideal, and that agreement of polynomial degree data forces agreement on the branch index
set.
-/

module
public import P.AuxiliaryBounds.B.BranchCertificateShearCompatibility
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.Quantitative2.BranchCertificateLemmas
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {ω : PrimeWeights2} {Y : ℕ} {ζ : ℝ}

theorem shifted_diff_mem_ideal (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : SampleDomain) :
    T.U' β N' o - T.U β N' o ∈ T.𝔞 :=
  ((T.exists_equiv_sub_mem_ideal_iff β N').choose_spec (coord2 Y 0 o) (coord2 Y 0 o) (coord2 (w.cosetFiberSize Y N') 2 o)
    (coord2 (w.cosetFiberSize Y N') 1 o)).mpr rfl

theorem mul_displacement_eq_mul_sub (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : SampleDomain) :
    T.H * T.scaledDifferenceQuotient β N' o = (T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) := by
  have hd := T.dvd _ (shifted_diff_mem_ideal T β (N' := N') o)
  rw [show T.scaledDifferenceQuotient β N' o = hd.choose from dif_pos hd]
  exact hd.choose_spec.symm

theorem branchIndex_eq_of_degree_eq (T : w.BranchCertificate ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {P : Nat.Primes} (hP : P ∈ ω.S) (u : 𝓞 L) {o o' : SampleDomain}
    (h₁ : T.affineBranchValue β N' (false, u) o = T.affineBranchValue β N' (false, u) o')
    (h₂ : T.affineBranchValue β N' (true, u + T.u P) o = T.affineBranchValue β N' (true, u + T.u P) o') :
    restrictTo (w.branchIndexSet Y N') o = restrictTo (w.branchIndexSet Y N') o' := by
  change T.U β N' o + u * T.scaledDifferenceQuotient β N' o = T.U β N' o' + u * T.scaledDifferenceQuotient β N' o' at h₁
  change T.U' β N' o + (u + T.u P) * T.scaledDifferenceQuotient β N' o = T.U' β N' o' + (u + T.u P) * T.scaledDifferenceQuotient β N' o' at h₂
  have hH : T.H ≠ 0 := fun h => T.unit P hP (by rw [h, map_zero])
  have hπ : T.H + (T.m₀ : 𝓞 L) * T.u P ≠ 0 := fun h => T.hResidueNeZero2 P hP (by rw [h, map_zero])
  have e₁ := mul_displacement_eq_mul_sub T β (N' := N') o
  have e₂ := mul_displacement_eq_mul_sub T β (N' := N') o'
  have key : (T.H + (T.m₀ : 𝓞 L) * T.u P) *
      ((T.U' β N' o - T.U β N' o) - (T.U' β N' o' - T.U β N' o')) = 0 := by
    linear_combination T.H * (h₂ - h₁) - T.u P * e₁ + T.u P * e₂
  have hD : T.U' β N' o - T.U β N' o = T.U' β N' o' - T.U β N' o' :=
    sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left hπ)
  have hy : T.scaledDifferenceQuotient β N' o = T.scaledDifferenceQuotient β N' o' := mul_left_cancel₀ hH (by rw [e₁, e₂, hD])
  have ha : T.U β N' o = T.U β N' o' := by
    rw [hy] at h₁
    exact add_right_cancel h₁
  have hb : T.U' β N' o = T.U' β N' o' := by linear_combination hD + ha
  have hU : T.firstBranchVector β N' o = T.firstBranchVector β N' o' := w.integerLift_injective β ha
  have hU' : T.secondBranchVector β N' o = T.secondBranchVector β N' o' := w.integerLift_injective β hb
  exact T.pair_index_mutual_dependence β hY hN o o' (by rw [pair2, hU, hU'])

end ZeroEstimates.Field.Quantitative2.BranchCertificateLemmas
