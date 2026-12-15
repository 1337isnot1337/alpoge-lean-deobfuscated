/- Reading edition
Proves the fiber mass is unchanged off sets with null image, equals the integral along a
measurable section when supported on its image, and always dominates such section
integrals.
-/

import P.GeometricBounds.H.HolomorphicRegularClosureLemmas

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} {n : ℕ} {U : BranchedDomain X n} {F G : X → ℝ≥0∞}

theorem mass_congr (h : EqOn F G U.Ω) : U.mass2 F = U.mass2 G :=
  lintegral_congr fun _ => tsum_congr fun x => h x.2.1

theorem mass_congr_off_null_image {N : Set X} (hN : volume (U.p '' N) = 0) (h : EqOn F G (U.Ω \ N)) :
    U.mass2 F = U.mass2 G := by
  refine lintegral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  exact tsum_congr fun x => h ⟨x.2.1, fun hx => hξ ⟨x, hx, x.2.2⟩⟩

theorem mass_eq_lintegral_section {S : Set (ComplexVec n)} {σ : ComplexVec n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (hF : ∀ x ∈ U.Ω, x ∉ σ '' S → F x = 0) :
    U.mass2 F = ∫⁻ ξ in S, F (σ ξ) := by
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ, tsum_eq_single (⟨σ ξ, hσ ξ hξ⟩ : U.stableLead ξ)]
    rintro ⟨x, hx, hp⟩ hNonzero
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hNonzero rfl
  · rw [indicator_of_notMem hξ]
    refine ENNReal.tsum_eq_zero.2 ?_
    rintro ⟨x, hx, hp⟩
    refine hF x hx ?_
    rintro ⟨ζ, hζ, rfl⟩
    obtain rfl : ζ = ξ := (hσ ζ hζ).2.symm.trans hp
    exact hξ hζ

theorem lintegral_section_le_mass {S : Set (ComplexVec n)} {σ : ComplexVec n → X} (hS : MeasurableSet S)
    (hσ : ∀ ξ ∈ S, σ ξ ∈ U.Ω ∧ U.p (σ ξ) = ξ) (F : X → ℝ≥0∞) : ∫⁻ ξ in S, F (σ ξ) ≤ U.mass2 F := by
  rw [← lintegral_indicator hS]
  refine lintegral_mono fun ξ => ?_
  by_cases hξ : ξ ∈ S
  · rw [indicator_of_mem hξ]
    exact ENNReal.le_tsum (f := fun x : U.stableLead ξ => F x) ⟨σ ξ, hσ ξ hξ⟩
  · simp [indicator_of_notMem hξ]

end ArithmeticCore.MilnorWood2.ChartCover2
