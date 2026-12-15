/- Reading edition
Studies the number of levels on which a sliced grid profile equals one throughout a
logarithmic interval of positive scale.
-/

module

public import P.Zeta.P.ProfileSlicingAndMass
public import P.Zeta.G.GridProfileScaleNormalization

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sliced_grid_profile_level_count {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    fullSliceCount (slice D Θ (tiltedProfileWeights (n := k) f h η r h β i) α) h η m =
      fullSliceCount (slice D Θ (tiltedProfileWeights (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (tiltedProfileWeights (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (tiltedProfileWeights (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, transformed_profile_eq_unit_scale f hh η r β i j μ]
  rw [e, level_count_rescale_eq_unit_scale _ hh]

end ZetaTheory.GridApproximation
