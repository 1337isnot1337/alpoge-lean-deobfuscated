/- Reading edition
Defines explicit constants from degree dependent height conductor bounds and proves that
these yield field level and global bounds, assuming the stated auxiliary hypotheses.
-/

module
public import P.Consequences.G.GaloisImageAndModularApproximationBounds
public import P.Consequences.E.ExplicitFullGaloisImageCriteria

@[expose] public section

namespace ArithmeticResults

open StatementData NumberField Real Module

noncomputable def conductorBoundConstant (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈explicitDegreeBound d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def ExplicitHeightConductorBounds : Prop :=
  LargeGaloisImageOfHeightRadicalBound → SLContainmentImpliesFullImage → ∀ A : ℕ → ℕ,
    (∀ d, FieldInequalityAt d (1 / 100) (A d)) →
    NumberFieldFullImageBound (conductorBoundConstant A) ∧ RationalFullImageBound (conductorBoundConstant A 1 1)

theorem field_bound_of_height_conductor {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : FieldInequalityAt (finrank ℚ F) ε A) :
    HeightRadicalBound2 F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem explicit_height_conductor_bounds : ExplicitHeightConductorBounds := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      NoComplexMultiplication W → p.Prime → conductorBoundConstant A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → GaloisImageIsGL W p := by
    intro F _ _ W p hΔ hNoCyclic hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have hpGe : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp hpGe hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (field_bound_of_height_conductor (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (hNoCyclic σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ hNoCyclic hp hB hD => key F W p hΔ hNoCyclic hp hB hD, ?_⟩
  intro W p hΔ hNoCyclic hp hB
  refine key ℚ W p hΔ hNoCyclic hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end ArithmeticResults
