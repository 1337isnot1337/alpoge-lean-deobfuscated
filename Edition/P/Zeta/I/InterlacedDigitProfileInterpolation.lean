/- Reading edition
Computes fiber interpolation for interlaced scaled profiles with an independent
stabilizer-fixed contribution and rewrites evaluation at a translated reciprocal as two
layered digit sums.
-/

module

public import P.ZeroEstimates.U.UniformProfileInterpolationTransfer
public import P.ZeroEstimates.S.ShiftedStepDecompositionAtPrimeFrame
public import P.ZeroEstimates.W.WeightedConeSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem fibre_interp_interlaced_profiles (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ i, ∀ μ ∈ admissibleWindow p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (t : ℝ≥0) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ admissibleWindow p, t * a m μ = t * c m μ ∨
      (2 * μ / N.card ≤ ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ∧
        ((t * a m μ : ℝ≥0) : ℝ) - (t * c m μ : ℝ≥0) ≤ μ))
    (hE : Uniform2 (pair2 E₁ E₂)) {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Indep (pair2 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, Invariant2 Z (y v)) (s : OnePoint (ZMod p)) :
    fibreInterp p N (fun v => pairedCone S n (t • a) (t • c) E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • pairedCone S n (t • a - transferAmount N.card (t • a) (t • c))
          (t • c + transferAmount N.card (t • a) (t • c)) E₁ E₂ s ⊞₂ fibreInterp p N y s := by
  have hScaledInterlacing : ∀ i, ∀ μ ∈ admissibleWindow p, (t • c) i μ ≤ (t • a) i μ ∧ (t • a) (i + 1) μ ≤ (t • c) i μ := by
    intro i μ hμ
    obtain ⟨h1, h2⟩ := hac i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h1 t.2, mul_le_mul_of_nonneg_left h2 t.2⟩
  exact fibreInterp_pairedCone_add_fixed S hW (ha.smul t) (hc.smul t) hScaledInterlacing hk hd hE hDataZ hy s

theorem layered_pair_at_add_inv {b e : ℕ → ℝ → ℝ≥0} (hb : IsDecreasingProfile n b) (he : IsDecreasingProfile n e)
    (hint : ∀ m, ∀ μ ∈ admissibleWindow p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) (hE : Uniform2 (pair2 E₁ E₂)) (wi : ℤ)
    (a : ℕ) (ha : (a : ZMod p) ≠ 0) :
    pairedCone S n b e E₁ E₂ (((wi : ZMod p) + (a : ZMod p)⁻¹ : ZMod p) : OnePoint (ZMod p)) =
      layeredDigitSum S n b (fun ω => (a : ZMod (p ^ n)) * (E₁ ω + (wi : ZMod (p ^ n)) * E₂ ω) + E₂ ω) ⊞₂
        layeredDigitSum S n e E₂ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ (c : ℕ → ℝ → ℝ≥0) (F : SampleDomain → ZMod (p ^ 0)), layeredDigitSum S 0 c F = 0 := by
      intro c F
      simp [layeredDigitSum, coneSum]
    simp only [pairedCone, component2, h0]
  have hdvd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  have hc : ∀ x : ZMod (p ^ n), slotCompression p 0 x = ZMod.castHom hdvd (ZMod p) x := by
    intro x
    rw [ZeroEstimates.Cone.slot_compression_zero_eq_val_cast, ZMod.castHom_apply, ZMod.cast_eq_val]
  apply projective_eq_digit_sums_of_frame S hb he hint hE
  refine ⟨!![(a : ZMod (p ^ n)), (a : ZMod (p ^ n)) * (wi : ZMod (p ^ n)) + 1; 0, 1], ?_, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of]
    simp only [mul_one, mul_zero, sub_zero]
    apply ZeroEstimates.Cone.isUnit_of_digit_ne_zero
    rw [hc, map_natCast]
    exact ha
  · funext ω
    simp [ratio_scalar_descends, Fin.sum_univ_two]
    ring
  · funext ω
    simp [ratio_scalar_descends, Fin.sum_univ_two]
  · refine ⟨Units.mk0 (a : ZMod p) ha, fun ω => ?_⟩
    have hai : (a : ZMod p) * (a : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [projectiveForm, hc, map_add, map_mul, map_natCast, map_intCast, Units.val_mk0, ZMod.natCast_zmod_val]
    linear_combination (-(ZMod.castHom hdvd (ZMod p) (E₂ ω))) * hai

end ZetaTheory.WeightedStepFiberCompatibility
