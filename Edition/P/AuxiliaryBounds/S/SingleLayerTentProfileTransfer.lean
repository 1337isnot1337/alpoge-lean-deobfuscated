/- Reading edition
Transfers a single-layer approximation property from a larger modulus to a normalized tent
profile at a smaller modulus with explicit changes to height and error bounds.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldApproximationClosure
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.L.LiftPropertyStability
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.AuxiliaryBounds.N.NormalizedAsymmetricTentWeight
public import P.AuxiliaryBounds.S.SingleLayerTentRescaling

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.Has2.congr_on_prime_support {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ}
    (h : w.Has2 ω S n a β q B e) : w.Has2 ω S n b β q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem Setup2.Has2.mono' {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.Has2 ω S n a β q B e) (hB : B ≤ B')
    (he : e ≤ e') : w.Has2 ω S n a β q B' e' := fun X hX => (h X hX).mono hB he

private theorem admissible_of_measurable_prime_weights {ω : PrimeWeights2} {S : ℝ} (hS : 1 ≤ S) (hLogBound28 : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => isDecreasingProfile_singleLayer (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((singleLayerProfile (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [singleLayerProfile, h, if_true]
      exact hgb P hP μ
    · simp only [singleLayerProfile, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using hLogBound28 P hP

theorem Setup2.has_normalized_tent_of_single_layer {w : Setup2 L} {ω : PrimeWeights2} {S G η l : ℝ} (hreg : w.GrowthScale ω S G) (hη : 0 < η)
    (hEtaLe7 : η ≤ 1 / 5) (hInvEtaLe3 : 1 / η ≤ S) (hLogBound28 : ∀ P ∈ ω.S, Real.log P ≤ S) {β : L ≃ₐ[ℚ] L} {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] (hq : w.SizeParams ω S 1 (fun _ : Unit => q)) (hq₁ : w.SizeParams ω S 1 (fun _ : Unit => q₁))
    (hScaledLe14 : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * normalizedTent η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (hOneLeE4 : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.Has2 ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) β (fun _ => q₁) B e) :
    w.Has2 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => (normalizedTent η (μ / l)).toNNReal) β
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have hThetaLeS : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile (f P)) :=
    admissible_of_measurable_prime_weights (by linarith) hLogBound28 (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.cut2 hreg hst hσ hq₁ hq (fun _ => hScaledLe14) hThetaLeS hB he
  have hFunEq : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => singleLayerProfile (f P) i μ - θ) =
      fun P (_ : Unit) => singleLayerProfile fun μ => f P μ - θ := by
    funext P α
    exact single_layer_profile_tsub (f P) θ
  rw [hFunEq] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (normalized_tent_nonneg hη _))]
    have := normalized_tent_le_half hη (μ / l)
    nlinarith
  have hst' : HasUniformProfileBounds ω S 1 (fun P (_ : Unit) => singleLayerProfile fun μ => f P μ - θ) :=
    admissible_of_measurable_prime_weights (by linarith) hLogBound28 (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have hcEq : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have hcLeS : (c : ℝ) ≤ S := by rw [hcEq]; exact hInvEtaLe3
  have hSmulEq : (c • fun (P : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => f P μ - θ) =
      fun P (_ : Unit) => singleLayerProfile (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact smul_single_layer_profile c _
  have hScaled : HasUniformProfileBounds ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => singleLayerProfile fun μ => f P μ - θ) := by
    rw [hSmulEq]
    refine admissible_of_measurable_prime_weights (by linarith) hLogBound28 (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [hcEq]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' hcLeS hScaled hq hB' hOneLeE4 (by rw [hcEq]; exact hce)
  rw [hcEq] at h2
  refine Setup2.Has2.congr_on_prime_support (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [smul_single_layer_profile]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact inv_eta_mul_tent_to_nnreal hη _

end ZeroEstimates.Field.Quantitative2
