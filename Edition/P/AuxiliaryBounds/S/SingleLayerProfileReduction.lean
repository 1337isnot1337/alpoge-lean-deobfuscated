/- Reading edition
Shows that repeated profile reduction preserves admissibility and transfers a single-layer
approximation bound to a new modulus with explicit cost and error increments.
-/

module
public import P.AuxiliaryBounds.R.ReducedProfileHasEstimateExistence
public import P.AuxiliaryBounds.D.DilatedProfilesAndShaving
public import P.ZeroEstimates.I.IteratedSquareRootDescentToQuarticBound

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
namespace ImportedChain
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def IsCovered (w : Setup2) (ω : PrimeWeights2) (S l : ℝ) (e : ℝ → ℝ≥0) (q : ℕ) [NeZero q] (B err : ℝ) : Prop :=
  w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => e (μ / l)) (fun _ => q) B err

def IsAdmissibleScaledProfile (l : ℝ) (e : ℝ → ℝ≥0) : Prop :=
  Measurable e ∧ (∀ x, e x ≤ 1) ∧ (∀ x, 0 ≤ x → (e x : ℝ) ≤ x) ∧ ∀ x, e x ≠ 0 → x ∈ Set.Icc (1 / l) 2

theorem IsAdmissibleScaledProfile.reduceProfile {l : ℝ} {e : ℝ → ℝ≥0} (h : IsAdmissibleScaledProfile l e) (k : ℕ) : IsAdmissibleScaledProfile l (reduceProfile k e) := by
  obtain ⟨hm, h1, hx, hs⟩ := h
  refine ⟨measurable_shaveStep k hm, fun x => (shaveStep_le k e x).trans (h1 x),
    fun x hx0 => (NNReal.coe_le_coe.mpr (shaveStep_le k e x)).trans (hx x hx0), fun x hNonzero => hs x ?_⟩
  intro h0
  apply hNonzero
  exact le_antisymm ((shaveStep_le k e x).trans h0.le) (by positivity)

theorem IsAdmissibleScaledProfile.iterate {l : ℝ} {e : ℝ → ℝ≥0} (h : IsAdmissibleScaledProfile l e) (k n : ℕ) :
    IsAdmissibleScaledProfile l ((ZeroEstimates.reduceProfile k)^[n] e) := by
  induction n generalizing e with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (h.reduceProfile k)

theorem exists_profile_reduction_bound : ∃ c : ℕ, ∀ (w : Setup2) (ω : PrimeWeights2) (S G L l B err : ℝ) (k b q q₀ : ℕ) [NeZero q]
    [NeZero q₀] (e : ℝ → ℝ≥0),
    GrowthScale ω S G → 2 ≤ L → L ^ c ≤ S → Real.log S ≤ L → (∀ P ∈ ω.S, Real.log P ≤ L) →
    S ^ 60 ≤ l → l ^ 2 ≤ G → IsAdmissibleScaledProfile l e → (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ L ^ 2 →
    (∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b) → Real.log b ≤ 30 * L → b ^ 4 ≤ q →
    Real.log q ≤ S ^ (1 / 4 : ℝ) → B ≤ l * S → err ≤ S ^ (-(1 / 2) : ℝ) → q₀ = Nat.sqrt q * b →
    IsCovered w ω S l e q₀ B err →
    IsCovered w ω S l (reduceProfile k e) q
      (B + Real.log (Nat.sqrt q) * (2 * (l * ∫ x, (reduceProfile k e x : ℝ)) - l * ∫ x, (e x : ℝ)) + l * L ^ c)
      (err + 10 / S) := by
  obtain ⟨c, hc⟩ := exists_reduced_profile_estimate
  refine ⟨c, fun w ω S G L l B err k b q q₀ _ _ e hreg hL hLc hS hP hl hGScale he hLogP hKCube hKLe hb hbL hbq hq hB
    hErrLe16 hq₀ h => ?_⟩
  have hS0 : (0 : ℝ) < S := by linarith [hreg.1]
  have hLPos : 0 < l := lt_of_lt_of_le (by positivity) hl
  obtain ⟨hem, he1, hex, hESpec⟩ := he
  have hScaledEDivEq : (fun μ => dilateProfile l e μ / l.toNNReal) = fun μ => e (μ / l) := funext (dilate_div_eq hLPos e)
  have hScaledTransformDivEq : (fun μ => reduceProfile k (dilateProfile l e) μ / l.toNNReal) = fun μ => reduceProfile k e (μ / l) := by
    rw [shaveStep_dilate hLPos]; exact funext (dilate_div_eq hLPos _)
  have hmeas : Measurable (dilateProfile l e) := by
    unfold dilateProfile
    exact measurable_const.mul (hem.comp (measurable_id.div_const l))
  have hScaledELeL : ∀ μ, (dilateProfile l e μ : ℝ) ≤ l := fun μ => by
    have := he1 (μ / l)
    simp only [dilateProfile, NNReal.coe_mul, Real.coe_toNNReal l hLPos.le]
    nlinarith [(e (μ / l)).2, NNReal.coe_le_coe.mpr this]
  have hScaledELeMu : ∀ μ, 0 ≤ μ → (dilateProfile l e μ : ℝ) ≤ μ := fun μ hμ => by
    have := hex (μ / l) (div_nonneg hμ hLPos.le)
    simp only [dilateProfile, NNReal.coe_mul, Real.coe_toNNReal l hLPos.le]
    calc l * (e (μ / l) : ℝ) ≤ l * (μ / l) := mul_le_mul_of_nonneg_left this hLPos.le
      _ = μ := by field_simp
  have hsupp : ∀ μ, dilateProfile l e μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l) := fun μ hμ => by
    have hNonzero : e (μ / l) ≠ 0 := fun h0 => hμ (by simp [dilateProfile, h0])
    obtain ⟨h1, h2⟩ := hESpec _ hNonzero
    constructor
    · exact (div_le_div_iff_of_pos_right hLPos).mp h1
    · have := (div_le_iff₀ hLPos).mp h2; linarith
  have hScaledFamilySpec : w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => dilateProfile l e μ / l.toNNReal)
      (fun _ => q₀) B err := by rw [hScaledEDivEq]; exact h
  have h1 := hc w ω S G L l B err k b q q₀ (dilateProfile l e) hreg hL hLc hS hP hl hGScale hmeas hScaledELeL hScaledELeMu hsupp hLogP hKCube hKLe
    hb hbL hbq hq hB hErrLe16 hq₀ hScaledFamilySpec
  rw [hScaledTransformDivEq] at h1
  unfold IsCovered
  refine has_mono2 w h1 (le_of_eq ?_) le_rfl
  rw [shaveStep_dilate hLPos, integral_dilate hLPos, integral_dilate hLPos]
  field_simp

end ImportedChain
end ZeroEstimates
