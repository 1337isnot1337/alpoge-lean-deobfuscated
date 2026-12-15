/- Reading edition
Combines the Eichler period statement, holomorphic fiber area formula, lattice
periodization bounds and tail contraction to prove k times the period covolume is at most
4π²c² times the Petersson norm squared.
-/

module
public import P.Consequences.D.DistinctPreimagesLatticeFiberCount
public import P.Consequences.E.EichlerIntegralFiberAreaIdentity

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem preimage_count_mul_covolume_le_petersson (hE : EichlerPeriodStatement) (hA : HolomorphicFiberAreaFormula) (hL : LatticePeriodizationIntegralBounds)
    (hT : CuspFormNormCosetDecompositionAndBound) {M : ℕ} (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair}
    {k : ℕ} {B : Set ℂ} (hM : 1 ≤ M) (hc : 1 ≤ c) (ha : a 1 ≠ 0) (hf : hasIntegralQCoefficients f a)
    (hP : hasScaledLatticePeriods (Gamma0 M) a c L) (hB : B.Countable) (hk : ∀ w ∉ B, hasDistinctPeriodPreimages M a c L k w) :
    (k : ℝ) * periodCovolume L ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 * peterssonNormSquared f := by
  have : NeZero M := ⟨by omega⟩
  set s : Set ℂ := ((↑) : ℍ → ℂ) '' ModularGroup.fd
  set S : SL(2, ℤ) ⧸ Gamma0 M → ℂ → ℝ≥0∞ := fun σ w =>
    ((s ∩ (fun z : ℂ => (c : ℂ) * eichlerIntegral a ((σ.out)⁻¹ • ofComplex z)) ⁻¹' {w}).encard : ℝ≥0∞)
  have hCosetBound := fun σ : SL(2, ℤ) ⧸ Gamma0 M =>
    eichler_fiber_count_area_formula hE hA f hM hc ha hf ((σ.out)⁻¹)
  have hmeas : AEMeasurable (fun w => ∑' σ, S σ w) :=
    AEMeasurable.tsum fun σ => (hCosetBound σ).1
  have hae : ∀ᵐ w : ℂ, (k : ℝ≥0∞) ≤ ∑' l : L.lattice, ∑' σ, S σ (w + l) := by
    have h0 : volume B = 0 := hB.measure_zero volume
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw
    exact distinct_preimages_le_tsum_fiber_card hP (hk w hw)
  have hIntegral := (hL L (fun w => ∑' σ, S σ w) k hmeas).1 hae
  have hint : ∫⁻ w, ∑' σ, S σ w =
      ENNReal.ofReal (4 * π ^ 2 * (c : ℝ) ^ 2) * ENNReal.ofReal (peterssonNormSquared f) := by
    rw [lintegral_tsum fun σ => (hCosetBound σ).1, (hT M f hM).1, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun σ => (hCosetBound σ).2
  have hP0 : 0 ≤ peterssonNormSquared f :=
    finsum_nonneg fun σ => integral_nonneg fun z => sq_nonneg _
  have hCoeffNonneg : 0 ≤ 4 * π ^ 2 * (c : ℝ) ^ 2 := by positivity
  rw [hint, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul hCoeffNonneg, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCoeffNonneg hP0)] at hIntegral
  exact hIntegral

end ArithmeticResults
