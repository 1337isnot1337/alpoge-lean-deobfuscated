/- Reading edition
Defines the rescaling of c·μ by p^⌊log_p(c·μ)⌋ into [1, p), proves measurability, a
logarithm formula, membership for positive inputs, preservation of admissible weights, and
integrability of weight products.
-/

module

public import P.PrimeCoordinates.T.TransportedFamilyWeightsAndGramIdentities

@[expose] public section

open MeasureTheory

open scoped NNReal

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

def liftArgumentPerm (p : ℕ) (c μ : ℝ) : ℝ := c * μ / (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋

namespace LogCircle

variable {p : ℕ} [hp : Fact p.Prime] {c μ : ℝ}


theorem one_lt_prime_cast2 : (1 : ℝ) < p := by
  exact_mod_cast hp.out.one_lt

omit hp in
theorem measurable_normalized_scaling (c : ℝ) : Measurable (liftArgumentPerm p c) := by
  exact (measurable_const.mul measurable_id).div (measurable_from_top.comp
    (Int.measurable_floor.comp
      ((Real.measurable_log.comp (measurable_const.mul measurable_id)).div_const _)))

theorem log_normalized_scaling (h : 0 < c * μ) :
    Real.log (liftArgumentPerm p c μ) = Real.log (c * μ) - ⌊Real.logb p (c * μ)⌋ * Real.log p := by
  rw [liftArgumentPerm, Real.log_div h.ne' (zpow_pos (by linarith [one_lt_prime_cast2 (p := p)]) _).ne',
    Real.log_zpow]

theorem normalized_scaling_mem_ico_of_mul_pos (h : 0 < c * μ) : liftArgumentPerm p c μ ∈ Set.Ico (1 : ℝ) p := by
  have hp1 : (1 : ℝ) < p := one_lt_prime_cast2
  have hpos : (0 : ℝ) < (p : ℝ) ^ ⌊Real.logb p (c * μ)⌋ := zpow_pos (by linarith) _
  refine ⟨by rw [liftArgumentPerm, le_div_iff₀ hpos, one_mul, ← Real.rpow_intCast,
    ← Real.le_logb_iff_rpow_le hp1 h]; exact Int.floor_le _, ?_⟩
  rw [liftArgumentPerm, div_lt_iff₀ hpos, mul_comm (p : ℝ), ← Real.rpow_intCast,
    ← Real.rpow_add_one (by linarith), ← Real.logb_lt_iff_lt_rpow hp1 h]
  exact Int.lt_floor_add_one _

theorem normalized_scaling_mem_of_mem (hc : 0 < c) (h : μ ∈ Set.Ico (1 : ℝ) p) :
    liftArgumentPerm p c μ ∈ Set.Ico (1 : ℝ) p := by
  exact normalized_scaling_mem_ico_of_mul_pos (mul_pos hc (lt_of_lt_of_le one_pos h.1))

theorem profile_comp_normalized_scaling {γ : ℝ → ℝ≥0} (h : isAdmissibleWeight p γ) (hc : 0 < c) :
    isAdmissibleWeight p (γ ∘ liftArgumentPerm p c) := by
  exact ⟨h.1.comp (measurable_normalized_scaling c),
    h.2.mono (by rintro _ ⟨μ, hμ, rfl⟩; exact ⟨_, normalized_scaling_mem_of_mem hc hμ, rfl⟩)⟩

theorem map_normalized_scaling_compl_null {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : 0 < c) :
    m.map (liftArgumentPerm p c) (Set.Ico 1 (p : ℝ))ᶜ = 0 := by
  rw [Measure.map_apply (measurable_normalized_scaling c) measurableSet_Ico.compl]
  exact measure_mono_null (fun μ hμ hMuMem => hμ (normalized_scaling_mem_of_mem hc hMuMem)) h

theorem integrable_mul_comp {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨⟨ϱ, hRhoBound⟩, ⟨rhoPrime, hRhoPrimeBound⟩⟩ := And.intro hγ.2 hγ'.2
  refine Integrable.of_bound
    ((hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real).aestronglyMeasurable) (ϱ * rhoPrime) ?_
  filter_upwards [show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact h] with μ hμ
  rw [norm_mul]
  exact mul_le_mul (by simpa using hRhoBound ⟨μ, hμ, rfl⟩) (by simpa using hRhoPrimeBound ⟨μ, hμ, rfl⟩)
    (norm_nonneg _) ϱ.2

end LogCircle

end AuxiliaryTheory.PrimeCoordinates
