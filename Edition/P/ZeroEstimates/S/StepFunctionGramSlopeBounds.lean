/- Reading edition
For a step function supported between two levels, bounds the increment of its Gram pairing
along an inclusion of lattice elements above and below by those levels times the change in
value.
-/

module
public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.V.ValuedLatticeDistanceBasics
public import P.ZeroEstimates.F.FiltrationGramDifferenceBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.HeightScores
open AuxiliaryTheory MetricCone CompleteCATZeroSpace
open Set

theorem gram_diff_bounds_of_step_range {𝔏 : Type} [CompleteValuedLattice 𝔏] (u : Filtration2 𝔏) {lo hi : ℝ} (hLoLeHi3 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ pairing2 (Filtration2.indicator2 B) u - pairing2 (Filtration2.indicator2 A) u ∧
      pairing2 (Filtration2.indicator2 B) u - pairing2 (Filtration2.indicator2 A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.translate2 (-lo)).step 0 = ⊤ := by rw [Filtration2.step_translate]; simpa using hlo
  have hShiftStepBot : ∀ a, hi - lo < a → (u.translate2 (-lo)).step a = ⊥ := fun a ha => by
    rw [Filtration2.step_translate]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := ZeroEstimates.Field.gram_boolIndicator_sub_bounds (u.translate2 (-lo)) le_rfl (by linarith) hs0 hShiftStepBot hAB
  rw [Filtration2.inner_translate_right, Filtration2.inner_translate_right, Filtration2.degree_indicator, Filtration2.degree_indicator] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end ZeroEstimates.Field.HeightScores
