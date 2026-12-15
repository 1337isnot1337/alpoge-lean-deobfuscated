/- Reading edition
Proves that an antitone function integrable on (0, ∞) is integrable on every tail, remains
integrable after shifting, and tends to zero at infinity when it is nonnegative.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory Set
namespace AuxiliaryTheory
variable {g : ℝ → ℝ}

theorem integrableOn_Ioi_of_antitone (anti : Antitone g) (int : IntegrableOn g (Ioi 0)) (a : ℝ) :
    IntegrableOn g (Ioi a) := by
  have hc : IntegrableOn g (Icc a 0) := (anti.antitoneOn _).integrableOn_isCompact isCompact_Icc
  refine (hc.union int).mono_set fun x hx => ?_
  rcases le_or_gt x 0 with h | h
  · exact Or.inl ⟨le_of_lt hx, h⟩
  · exact Or.inr h

theorem integrableOn_Ioi_add_of_antitone (anti : Antitone g) (int : IntegrableOn g (Ioi 0))
    (s : ℝ) :
    IntegrableOn (fun r => g (r + s)) (Ioi 0) := by
  have h := integrableOn_Ioi_of_antitone anti int s
  have e := (measurePreserving_add_right (volume : Measure ℝ) s).integrableOn_comp_preimage
    (measurableEmbedding_addRight s) (f := g) (s := Ioi s)
  have hpre : (fun r => r + s) ⁻¹' Ioi s = Ioi 0 := by ext r; simp
  rw [hpre] at e
  exact e.2 h

theorem tendsto_zero_of_antitone_integrableOn (anti : Antitone g) (pos : ∀ r, 0 ≤ g r)
    (int : IntegrableOn g (Ioi 0)) :
    Tendsto g atTop (𝓝 0) := by
  have hbdd : BddBelow (range g) := ⟨0, by rintro _ ⟨r, rfl⟩; exact pos r⟩
  have hlim := tendsto_atTop_ciInf anti hbdd
  suffices h : ⨅ r, g r = 0 by rwa [h] at hlim
  by_contra hNonzero
  have hL : 0 < ⨅ r, g r := lt_of_le_of_ne (le_ciInf pos) (Ne.symm hNonzero)
  have hc : IntegrableOn (fun _ : ℝ => ⨅ r, g r) (Ioi 0) :=
    Integrable.mono' int aestronglyMeasurable_const (Eventually.of_forall fun r => by
      rw [Real.norm_of_nonneg hL.le]; exact ciInf_le hbdd r)
  rw [integrableOn_const_iff] at hc
  simp [hL.ne'] at hc
end AuxiliaryTheory
