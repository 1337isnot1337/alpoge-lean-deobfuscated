/- Reading edition
Combines a local section integral bound with exponential comparisons for logarithmic
weights to derive weighted pointwise estimates from polydisc means.
-/

import P.GeometricBounds.C.CanonicalWeightFromLocalEstimates

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ArithmeticModel
open Hyperbolic2 (ComplexVec)

private lemma mass_mono {X : Type} {n : ℕ} (U : BranchedDomain X n) {g h : X → ℝ≥0∞} (hgh : ∀ x, g x ≤ h x) :
    U.mass2 g ≤ U.mass2 h :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => hgh x

private lemma lintegral_section_le_mass2 {X : Type} {n : ℕ} (U : BranchedDomain X n) {s : Set (ComplexVec n)}
    (hs : MeasurableSet s) (σ : ComplexVec n → X) (hσ : ∀ ξ ∈ s, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (g : X → ℝ≥0∞) :
    ∫⁻ ξ in s, g (σ ξ) ≤ U.mass2 g :=
  calc ∫⁻ ξ in s, g (σ ξ) ≤ ∫⁻ ξ in s, ∑' x : U.stableLead ξ, g x :=
        setLIntegral_mono' hs fun ξ hξ =>
          ENNReal.le_tsum (f := fun x : U.stableLead ξ => g x) ⟨σ ξ, (hσ ξ hξ).1, (hσ ξ hξ).2⟩
    _ ≤ U.mass2 g := setLIntegral_le_lintegral _ _

private lemma enorm_sq_eq_ofReal_norm_sq (a : ℂ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma exp_bounds_of_log_norm_sq {l : ℂ} {φ K : ℝ} (hl : l ≠ 0) (h : |φ - Real.log (‖l‖ ^ 2)| ≤ K) :
    (‖l‖ ^ 2)⁻¹ ≤ Real.exp K * Real.exp (-φ) ∧ ‖l‖ ^ 2 ≤ Real.exp K * Real.exp φ := by
  have hpos : 0 < ‖l‖ ^ 2 := by positivity
  obtain ⟨h1, h2⟩ := abs_le.mp h
  rw [← Real.exp_add, ← Real.exp_add]
  constructor
  · rw [← Real.exp_log hpos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr (by linarith)

theorem weighted_pointwise_bound_reduction : WeightedPointwiseBoundReduction := by
  intro hChange mean n X _ U T φ hU hT hφ hl
  obtain ⟨l, hL, K, hK⟩ := hl
  refine ⟨Real.exp (2 * K), (Real.exp_pos _).le, ?_⟩
  intro X' _ π e f M zetaZero ρ τ hπ hf hM hρ hZetaZero hPoly hτ hTauSpec
  obtain ⟨hV, -, hι⟩ := hT
  have hVs : T.V.IsFiniteCover := hV.1
  have hJHolomorphic : T.V.IsRegularAlong T.J := hV.2.2.2.2.1.1
  have hJNe : ∀ x ∈ T.V.Ω, T.J x ≠ 0 := hV.2.2.2.2.2.1
  have hVU : T.V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, hPOpen, -⟩ := hV.2.2.1
    intro x hx
    rw [hPOpen] at hx
    exact hx.1
  obtain ⟨-, hPull, -, hMass, -⟩ := (hChange.change n X U T.V T.J hU hV).2.2.2 X' π e hπ
  set S := {ζ ∈ polydisc zetaZero ρ | MvPolynomial.eval ζ T.V.Δ ≠ 0}
  have hS : S = polydisc zetaZero ρ ∩ T.regularLocus := by
    ext ζ
    exact ⟨fun h => ⟨h.1, hPoly h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hSMeas : MeasurableSet S := hS ▸ hτ.1.measurableSet
  set F : ComplexVec n → ℂ := fun ζ => f (τ ζ) / (T.J (T.ι ζ) * l ζ) with hFDef
  have hden : ∀ ζ ∈ T.regularLocus, T.J (T.ι ζ) * l ζ ≠ 0 := fun ζ hζ =>
    mul_ne_zero (hJNe _ (hι.2.2 ζ hζ).1) (hK ζ hζ).1
  have hFDiff : DifferentiableOn ℂ F S := by
    rw [hS]
    have hfτ : DifferentiableOn ℂ (f ∘ τ) (polydisc zetaZero ρ ∩ T.regularLocus) := hPull f hf _ _ hτ
    have hJDiff : DifferentiableOn ℂ (T.J ∘ T.ι) T.regularLocus := hJHolomorphic _ _ hι
    refine (hfτ.mul (((hJDiff.mono inter_subset_right).mul (hL.mono inter_subset_right)).inv
      fun ζ hζ => hden ζ hζ.2)).congr fun ζ _ => ?_
    simp [hFDef, div_eq_mul_inv]
  have hMeanF := mean n zetaZero ρ T.V.Δ F hρ hZetaZero.2 hFDiff
  set g : X' → ℝ≥0∞ := fun z => ENNReal.ofReal (‖f z / T.J (π z)‖ ^ 2 * Real.exp (-φ (π z))) with hgDef
  have hPiCont : ∀ z ∈ π ⁻¹' T.V.Ω, ContinuousAt π z := fun z hz => hπ.1.continuousAt (hVU hz)
  have hfc : ContinuousOn f (π ⁻¹' U.Ω) :=
    (hChange.hAddition3 n X' (U.pull π) (hChange.cover n X X' U π e hU.1 hπ).1).2.2.2.2.2.1 f hf
  have hJCont : ContinuousOn T.J T.V.Ω := (hChange.hAddition3 n X T.V hVs).2.2.2.2.2.1 T.J hJHolomorphic
  have hJContinuous : ContinuousOn (fun z => T.J (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hJCont (π z) hz).comp (hPiCont z hz).continuousWithinAt fun _ hw => hw
  have hPhiCont : ContinuousOn (fun z => φ (π z)) (π ⁻¹' T.V.Ω) := fun z hz =>
    (hφ (π z) (hVU hz)).comp (hPiCont z hz).continuousWithinAt fun _ hw => hVU hw
  have hGCont : ContinuousOn g (π ⁻¹' T.V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((hfc.mono (preimage_mono hVU)).div hJContinuous fun z hz => hJNe _ hz).norm.pow 2).mul hPhiCont.neg.rexp)
  have hFg : ∀ ζ ∈ S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K) * g (τ ζ) := by
    intro ζ hζ
    have hζ' : ζ ∈ polydisc zetaZero ρ ∩ T.regularLocus := hS ▸ hζ
    have hK2 := (hK ζ hζ'.2).1
    rw [enorm_sq_eq_ofReal_norm_sq, hgDef, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    simp only [hFDef, hTauSpec ζ hζ']
    rw [← div_div, norm_div (f (τ ζ) / _), div_pow, div_eq_mul_inv]
    calc ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (‖l ζ‖ ^ 2)⁻¹
        ≤ ‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * (Real.exp K * Real.exp (-φ (T.ι ζ))) :=
          mul_le_mul_of_nonneg_left (exp_bounds_of_log_norm_sq hK2 (hK ζ hζ'.2).2).1 (by positivity)
      _ = Real.exp K * (‖f (τ ζ) / T.J (T.ι ζ)‖ ^ 2 * Real.exp (-φ (T.ι ζ))) := by ring
  have hIntLe : (T.V.pull π).mass2 g ≤ M := by
    rw [hMass g hGCont]
    refine le_trans (mass_mono _ fun z => ?_) hM
    rw [enorm_sq_eq_ofReal_norm_sq, enorm_sq_eq_ofReal_norm_sq, hgDef, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hJZero3 : T.J (π z) = 0
    · rw [hJZero3, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [← mul_assoc, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  have hint : ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ENNReal.ofReal (Real.exp K * M) := by
    calc ∫⁻ ζ in S, ‖F ζ‖ₑ ^ 2 ≤ ∫⁻ ζ in S, ENNReal.ofReal (Real.exp K) * g (τ ζ) := setLIntegral_mono' hSMeas hFg
      _ = ENNReal.ofReal (Real.exp K) * ∫⁻ ζ in S, g (τ ζ) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp K) * M := by
          gcongr
          exact (lintegral_section_le_mass2 (T.V.pull π) hSMeas τ (hS ▸ hτ.2.2) g).trans hIntLe
      _ = ENNReal.ofReal (Real.exp K * M) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_coe_nnreal]
  have hA : ‖F zetaZero‖ ^ 2 * ∏ i, ρ i ^ 2 ≤ Real.exp K * M :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hMeanF.trans hint)
  have hRes := (exp_bounds_of_log_norm_sq (hK zetaZero hZetaZero).1 (hK zetaZero hZetaZero).2).2
  have hfeq : ‖f (τ zetaZero)‖ ^ 2 = ‖F zetaZero‖ ^ 2 * (‖T.J (T.ι zetaZero)‖ ^ 2 * ‖l zetaZero‖ ^ 2) := by
    have : f (τ zetaZero) = F zetaZero * (T.J (T.ι zetaZero) * l zetaZero) := (div_mul_cancel₀ _ (hden zetaZero hZetaZero)).symm
    rw [this, norm_mul, norm_mul, mul_pow, mul_pow]
  calc ‖f (τ zetaZero)‖ ^ 2 * ∏ i, ρ i ^ 2 = (‖F zetaZero‖ ^ 2 * ∏ i, ρ i ^ 2) * (‖T.J (T.ι zetaZero)‖ ^ 2 * ‖l zetaZero‖ ^ 2) := by
        rw [hfeq]; ring
    _ ≤ (Real.exp K * M) * (‖T.J (T.ι zetaZero)‖ ^ 2 * (Real.exp K * Real.exp (φ (T.ι zetaZero)))) :=
        mul_le_mul hA (mul_le_mul_of_nonneg_left hRes (by positivity)) (by positivity) (by positivity)
    _ = Real.exp (2 * K) * M * Real.exp (φ (T.ι zetaZero)) * ‖T.J (T.ι zetaZero)‖ ^ 2 := by
        rw [show 2 * K = K + K by ring, Real.exp_add]; ring

end ArithmeticCore.MilnorWood2.ArithmeticModel
