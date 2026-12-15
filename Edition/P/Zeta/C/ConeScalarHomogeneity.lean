/- Reading edition
Proves that the cone construction for decreasing profiles commutes with nonnegative scalar
multiplication, both for a single residue and for box sums over Galois-indexed residues.
-/

module
public import P.Zeta.G.GatheredPointResidueApproximation
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ConeScaling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

theorem lower_tail_factor_le_two_div_pow {G e d cl B₁ B₂ Λ : ℝ} (hG : 100 ≤ G) (he0 : 0 < e) (he1 : e ≤ 1 / 100) (hPowDvdPow : 0 ≤ d)
    (hd : d ≤ G) (hClosed4 : cl ≤ G) (hB₁ : B₁ ≤ 100 * G ^ 5 / e) (hB₂ : B₂ ≤ 100 * G ^ 5 / e)
    (hΛ : (G / e) ^ 20 ≤ Λ) :
    d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) / (e ^ 2 / (8 * (6 * G)) * Λ) ≤ 1 / 10 := by
  set M := G / e with hMDef
  have hM : 10 ^ 4 ≤ M := by rw [hMDef, le_div_iff₀ he0]; nlinarith
  have hGEqME : G = M * e := by rw [hMDef, div_mul_cancel₀ _ he0.ne']
  have hMNonneg : 0 ≤ M := by linarith
  have hMPowLower : (10 : ℝ) ^ 8 ≤ M ^ 13 :=
    le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ M) (by norm_num : 2 ≤ 13))
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hGPos : 0 < G := by linarith
  have hGCube3 : G ^ 3 ≤ G ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hnum : B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e) ≤ 272 * G ^ 5 / e := by
    have h1 : cl * (6 * G) * (2 * (6 * G) / e) ≤ G * (6 * G) * (2 * (6 * G) / e) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hClosed4 (by positivity)) (by positivity)
    have h2 : G * (6 * G) * (2 * (6 * G) / e) = 72 * (G ^ 3 / e) := by ring
    have h3 : G ^ 3 / e ≤ G ^ 5 / e := div_le_div_of_nonneg_right hGCube3 he0.le
    have h4 : 100 * G ^ 5 / e = 100 * (G ^ 5 / e) := by ring
    have h5 : 272 * G ^ 5 / e = 272 * (G ^ 5 / e) := by ring
    rw [h4] at hB₁ hB₂
    rw [h5]
    linarith
  have hdn : d * (B₁ + B₂ + cl * (6 * G) * (2 * (6 * G) / e)) ≤ 272 * G ^ 6 / e := by
    have h1 := mul_le_mul_of_nonneg_left hnum hPowDvdPow
    have h2 : d * (272 * G ^ 5 / e) ≤ G * (272 * G ^ 5 / e) := mul_le_mul_of_nonneg_right hd (by positivity)
    have h3 : G * (272 * G ^ 5 / e) = 272 * G ^ 6 / e := by ring
    linarith
  have key : 130560 * G ^ 7 ≤ e ^ 3 * Λ := by
    have h1 : 130560 * G ^ 7 = (M ^ 7 * e ^ 3) * (130560 * e ^ 4) := by rw [hGEqME]; ring
    have hEFourthLeOne : e ^ 4 ≤ 1 := pow_le_one₀ he0.le (by linarith)
    have h2 : (M ^ 7 * e ^ 3) * (130560 * e ^ 4) ≤ (M ^ 7 * e ^ 3) * M ^ 13 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h3 : (M ^ 7 * e ^ 3) * M ^ 13 = e ^ 3 * M ^ 20 := by ring
    have h4 : e ^ 3 * M ^ 20 ≤ e ^ 3 * Λ := mul_le_mul_of_nonneg_left hΛ (by positivity)
    linarith
  have hpos : 0 < e ^ 2 / (8 * (6 * G)) * Λ := by positivity
  rw [div_le_iff₀ hpos]
  have hr : 272 * G ^ 6 / e ≤ 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) := by
    have hL : 272 * G ^ 6 / e = 130560 * G ^ 7 / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    have hR : 1 / 10 * (e ^ 2 / (8 * (6 * G)) * Λ) = e ^ 3 * Λ / (480 * G * e) := by
      first | (field_simp; ring) | field_simp
    rw [hL, hR]
    exact div_le_div_of_nonneg_right key (by positivity)
  linarith

theorem cone_smul (w₀ : ZeroEstimates.Setup2) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (κ : ℝ≥0)
    {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) : w₀.cone2 P n (κ • a) E = κ • w₀.cone2 P n a E := by
  unfold ZeroEstimates.Setup2.cone2
  split_ifs with h7
  · rw [ZeroEstimates.Cone.layeredDigitSum_smul (w₀.sys P h7) ha κ hE, Core.pushforward_smul]
  · exact (MetricCone.smul_zero2 κ).symm

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem boxSum_cone_smul (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (P : Nat.Primes) {n : ℕ} {a : ZetaTheory.GaloisWeightFamily L}
    (ha : ∀ τ, IsDecreasingProfile n (a τ)) (κ : ℝ≥0) (E : Unit × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 fun o i => E i o) :
    (coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P n ((κ • a) p.2) (E p)) =
      κ • coneSum Finset.univ fun p : Unit × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P n (a p.2) (E p) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  rw [ZeroEstimates.smul_box_sum]
  refine congrArg _ (funext fun p => ?_)
  exact cone_smul w.toBase5 P (ha p.2) κ (nondegenerate_component3 (q := fun _ => (P : ℕ) ^ n) hE p)

end ZetaTheory.RealizationSystem.ConeScaling
