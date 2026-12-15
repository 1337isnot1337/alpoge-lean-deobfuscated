/- Reading edition
Shows the bounded filtration property holds for zero and scaled indicators, is additive
under box sums, and extends to folded lists and finite weighted sums of indicators.
-/

module
public import P.AuxiliaryBounds.F.FixedSubspaceAtomicDecomposition

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace BoundedFiltrations
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def BoundedFiltration {M : Type*} [CompleteValuedLattice M] (x : Filtration2 M) (A : ℝ) : Prop :=
  (∀ a ≤ 0, x.step a = ⊤) ∧ ∀ a, A < a → x.step a = ⊥

theorem boundedFiltration_zero {M : Type*} [CompleteValuedLattice M] : BoundedFiltration (0 : Filtration2 M) 0 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [Filtration2.zero_step, if_pos ha]
  · rw [Filtration2.zero_step, if_neg (not_le.mpr ha)]

theorem boundedFiltration_smul_indicator {M : Type*} [CompleteValuedLattice M] (c : ℝ≥0) (T : M) :
    BoundedFiltration (c • Filtration2.indicator2 T) (c : ℝ) := by
  by_cases hc : c = 0
  · subst hc
    rw [MetricCone.zero_smul2]
    simpa using (boundedFiltration_zero : BoundedFiltration (0 : Filtration2 M) 0)
  · have hpos : (0 : ℝ) < c := lt_of_le_of_ne c.2 (fun h => hc (NNReal.coe_eq_zero.mp h.symm))
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · rw [Filtration2.smul_step_of_ne_zero hc]
      exact Filtration2.step_indicator_of_nonpos T (div_nonpos_of_nonpos_of_nonneg ha hpos.le)
    · rw [Filtration2.smul_step_of_ne_zero hc]
      exact Filtration2.step_indicator_of_one_lt T ((one_lt_div hpos).mpr ha)

theorem boundedFiltration_add {M : Type*} [CompleteValuedLattice M] {x y : Filtration2 M} {A B : ℝ} (hx : BoundedFiltration x A)
    (hy : BoundedFiltration y B) : BoundedFiltration (x ⊞₂ y) (A + B) := by
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · rw [Filtration2.box_step_eq_iSup_int]
    refine le_antisymm le_top (le_iInf₂ fun c' hc' => ?_)
    have hcLt : c' < c := hc'
    refine le_trans ?_ (le_iSup (fun a => x.step a ⊓ y.step (c' - a)) (c' / 2))
    rw [hx.1 _ (by linarith), hy.1 _ (by linarith), inf_top_eq]
  · rw [Filtration2.box_step_eq_iSup_int]
    refine le_antisymm ?_ bot_le
    have hm : (A + B + c) / 2 ∈ Set.Iio c := by
      show (A + B + c) / 2 < c
      linarith
    refine le_trans (iInf₂_le ((A + B + c) / 2) hm) (iSup_le fun a => ?_)
    by_cases ha : A < a
    · rw [hx.2 a ha, bot_inf_eq]
    · rw [hy.2 _ (by linarith), inf_bot_eq]

theorem boundedFiltration_foldr {M : Type*} [CompleteValuedLattice M] {ι : Type} (u : ι → Filtration2 M) (r : ι → ℝ)
    (hu : ∀ j, BoundedFiltration (u j) (r j)) (l : List ι) :
    BoundedFiltration ((l.map u).foldr (· ⊞₂ ·) 0) (l.map r).sum := by
  induction l with
  | nil => simpa using (boundedFiltration_zero : BoundedFiltration (0 : Filtration2 M) 0)
  | cons j l ih =>
    simpa only [List.map_cons, List.foldr_cons, List.sum_cons] using boundedFiltration_add (hu j) ih

theorem boundedFiltration_finsetSum {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (c : Fin k → ℝ≥0) :
    (∀ a ≤ 0, (coneSum Finset.univ fun j => c j • Filtration2.indicator2 (T j)).step a = ⊤) ∧
      ∀ a, ∑ j, (c j : ℝ) < a → (coneSum Finset.univ fun j => c j • Filtration2.indicator2 (T j)).step a = ⊥ := by
  have key := boundedFiltration_foldr (fun j => c j • Filtration2.indicator2 (T j)) (fun j => (c j : ℝ))
    (fun j => boundedFiltration_smul_indicator (c j) (T j)) (Finset.univ : Finset (Fin k)).toList
  rw [Finset.sum_map_toList] at key
  exact key

end BoundedFiltrations

end ZeroEstimates.Field
