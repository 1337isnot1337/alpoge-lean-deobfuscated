/- Reading edition
Defines a covering property for single-layer profiles and proves under many explicit size
conditions that it propagates from a smaller modulus to a larger one with controlled bound
and error growth.
-/

module
public import P.AuxiliaryBounds.G.GaloisReducedProfileEstimate
public import P.AuxiliaryBounds.C.ChainHypothesisMonotonicity
public import P.ZeroEstimates.I.IteratedSquareRootDescentToQuarticBound
public import P.AuxiliaryBounds.S.SingleLayerProfileReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace ImportedChain

def IsCovered {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L) (ω : PrimeWeights2) (S l : ℝ)
    (e : ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => e (μ / l)) β (fun _ => q) B err

theorem exists_profile_reduction_bound (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → xVal2 ^ c ≤ S → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → ZeroEstimates.ImportedChain.IsAdmissibleScaledProfile l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ xVal2 ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * xVal2 → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    IsCovered w ω S l e β q₀ B err →
    IsCovered w ω S l (reduceProfile k e) β q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (reduceProfile k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * xVal2 ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := ZeroEstimates.Field.Quantitative2.exists_reduced_profile_estimate L
  refine ⟨c, fun w ω β S G xVal2 l B err k b q q₀ _ _ e hreg hCLarge hL hLc hS hP hl hGScale he hLogP hKCube hKLe hb hbL hbq hq hB
    hErrLe16 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1.1]
  have hLPos : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, hEAux⟩ := he
  have hScaledEDivEq : (fun μ => ZeroEstimates.ImportedChain.dilateProfile l e μ / l.toNNReal) = fun μ => e (μ / l) :=
    funext (ZeroEstimates.ImportedChain.dilate_div_eq hLPos e)
  have hScaledTransformDivEq : (fun μ => reduceProfile k (ZeroEstimates.ImportedChain.dilateProfile l e) μ / l.toNNReal) = fun μ => reduceProfile k e (μ / l) := by
    rw [ZeroEstimates.ImportedChain.shaveStep_dilate hLPos]; exact funext (ZeroEstimates.ImportedChain.dilate_div_eq hLPos _)
  have hmeas : Measurable (ZeroEstimates.ImportedChain.dilateProfile l e) := by
    unfold ZeroEstimates.ImportedChain.dilateProfile
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have hScaledELeL : ∀ μ, (ZeroEstimates.ImportedChain.dilateProfile l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [ZeroEstimates.ImportedChain.dilateProfile, NNReal.coe_mul, Real.coe_toNNReal l hLPos.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have hScaledELeMu : ∀ μ, 0 ≤ μ → (ZeroEstimates.ImportedChain.dilateProfile l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ hLPos.le)
    simp only [ZeroEstimates.ImportedChain.dilateProfile, NNReal.coe_mul, Real.coe_toNNReal l hLPos.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this hLPos.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, ZeroEstimates.ImportedChain.dilateProfile l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have hEAtQuotientNeZero : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [ZeroEstimates.ImportedChain.dilateProfile, h0])
    obtain ⟨h1, h2⟩ := hEAux _ hEAtQuotientNeZero
    constructor
    · exact (div_le_div_iff_of_pos_right hLPos).mp h1
    · have := (div_le_iff₀ hLPos).mp h2; linarith
  have hUnitFamilyProp : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) =>
      singleLayerProfile fun μ => ZeroEstimates.ImportedChain.dilateProfile l e μ / l.toNNReal) β (fun _ => q₀) B err := by
    rw [hScaledEDivEq]; exact h
  have h1 := hc w ω β S G xVal2 l B err k b q q₀ (ZeroEstimates.ImportedChain.dilateProfile l e) hreg hCLarge hL hLc hS hP hl hGScale hmeas hScaledELeL hScaledELeMu
    hsupp hLogP hKCube hKLe hb hbL hbq hq hB hErrLe16 hq₀ hUnitFamilyProp
  rw [hScaledTransformDivEq] at h1
  unfold IsCovered
  refine ZeroEstimates.Field.Quantitative2.ImportedChain.has_mono2 w h1 (le_of_eq ?_) le_rfl
  rw [ZeroEstimates.ImportedChain.shaveStep_dilate hLPos, ZeroEstimates.ImportedChain.integral_dilate hLPos, ZeroEstimates.ImportedChain.integral_dilate hLPos]
  field_simp

end ImportedChain

end ZeroEstimates.Field.Quantitative2
