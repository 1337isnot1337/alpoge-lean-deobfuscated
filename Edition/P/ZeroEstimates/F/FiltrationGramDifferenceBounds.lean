/- Reading edition
Bounds the difference of filtration Gram pairings of two ordered lattice indicators
between lower and upper multiples of their valuation difference when the filtration steps
lie in a bounded interval.
-/

module
public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.V.ValuedLatticeDistanceBasics

@[expose] public section

noncomputable section
open scoped BigOperators
open MeasureTheory Set
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

theorem gram_boolIndicator_sub_bounds {𝔏 : Type} [CompleteValuedLattice 𝔏] (u : Filtration2 𝔏) {lo hi : ℝ} (hLoPos3 : 0 ≤ lo) (hLoLeHi3 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ pairing2 (Filtration2.indicator2 B) u - pairing2 (Filtration2.indicator2 A) u ∧
      pairing2 (Filtration2.indicator2 B) u - pairing2 (Filtration2.indicator2 A) u ≤ hi * (val B - val A) := by
  set D := val B - val A
  set g : ℝ → ℝ := fun a =>
    (val (B ⊓ u.step a) - if a ≤ 0 then val B else 0) - (val (A ⊓ u.step a) - if a ≤ 0 then val A else 0)
  have hint : Integrable g := (Filtration2.integrable_centered_val_inf_step B u).sub (Filtration2.integrable_centered_val_inf_step A u)
  have heq : pairing2 (Filtration2.indicator2 B) u - pairing2 (Filtration2.indicator2 A) u = ∫ a, g a := by
    rw [Filtration2.inner_indicator_eq_integral, Filtration2.inner_indicator_eq_integral,
      ← integral_sub (Filtration2.integrable_centered_val_inf_step B u) (Filtration2.integrable_centered_val_inf_step A u)]
  have htop : ∀ a, a ≤ lo → u.step a = ⊤ := fun a ha => top_unique (hlo ▸ u.anti ha)
  have hmono : ∀ a, 0 ≤ val (B ⊓ u.step a) - val (A ⊓ u.step a) := fun a =>
    sub_nonneg.2 (Filtration2.val_mono (inf_le_inf_right _ hAB))
  have hle : ∀ a, val (B ⊓ u.step a) - val (A ⊓ u.step a) ≤ D := fun a => by
    have := ValuedLattice.val_inf_sub_le_of_le (u.step a) hAB
    rw [inf_comm (u.step a) B, inf_comm (u.step a) A] at this
    exact this
  have hind : ∀ c : ℝ, Integrable ((Ioc (0 : ℝ) c).indicator fun _ => D) := fun c =>
    (integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_const (by simp))
  have hIntegralIndicator : ∀ c : ℝ, 0 ≤ c → ∫ a, (Ioc (0 : ℝ) c).indicator (fun _ => D) a = c * D := fun c hc => by
    rw [integral_indicator_const _ measurableSet_Ioc]
    simp [Real.volume_real_Ioc, hc]
  refine ⟨?_, ?_⟩
  · rw [heq, ← hIntegralIndicator lo hLoPos3]
    refine integral_mono (hind lo) hint fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans hLoPos3)
      have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ lo
      · have hs := htop a h1
        have hmem : a ∈ Ioc (0 : ℝ) lo := ⟨lt_of_not_ge h0, h1⟩
        simp [g, indicator_of_mem hmem, h0, hs, D]
      · have hmem : a ∉ Ioc (0 : ℝ) lo := fun h => h1 h.2
        rw [indicator_of_notMem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hmono a
  · rw [heq, ← hIntegralIndicator hi (hLoPos3.trans hLoLeHi3)]
    refine integral_mono hint (hind hi) fun a => ?_
    by_cases h0 : a ≤ 0
    · have hs := htop a (h0.trans hLoPos3)
      have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => absurd h.1 (not_lt.2 h0)
      rw [indicator_of_notMem hmem]
      simp [g, h0, hs]
    · by_cases h1 : a ≤ hi
      · have hmem : a ∈ Ioc (0 : ℝ) hi := ⟨lt_of_not_ge h0, h1⟩
        rw [indicator_of_mem hmem]
        simp only [g, h0, if_false, sub_zero]
        exact hle a
      · have hmem : a ∉ Ioc (0 : ℝ) hi := fun h => h1 h.2
        have hs := hhi a (lt_of_not_ge h1)
        rw [indicator_of_notMem hmem]
        simp [g, h0, hs]

end ZeroEstimates.Field
