/- Reading edition
Expresses the height of a nonzero generic fibre of expansion data as a finite sum of
negated Frobenius family scores of its filtration steps.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.N.NormalizedDegreeUnderFieldExtension
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroEstimates.Field.ReductionErrorBounds
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem height_generic_fiber_eq_step_sum {k : ℕ} (E : h.ExpansionData k) {p : L × L} (hp : p ≠ 0) :
    h.negativeDegreeIntegral (E.supportFiltration.eval2 p) = ∑ j ∈ Finset.range (2 * E.degree2), -h.normalizedDegreeScore ((E.supportFiltration.eval2 p).step (E.degree2 - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := LocalModels.Data2.supportFiltration_eval_boundedBy E.toData2 hp
  set y := E.supportFiltration.eval2 p with hy
  set R := E.degree2 with hR
  have h0 : h.normalizedDegreeScore (⊤ : h.W.M.Sub Unit) = 0 := Ext.score_top h.toExt
  have h1 : h.normalizedDegreeScore (⊥ : h.W.M.Sub Unit) = 0 := Ext.score_bot h.toExt
  have hImageEq : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.normalizedDegreeScore (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.normalizedDegreeScore (y.step n) := by
    rw [← hImageEq, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have hStepSum : ∀ a : ℝ, h.normalizedDegreeScore (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.normalizedDegreeScore (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.normalizedDegreeScore (y.step n)) a =
        if ⌈a⌉ = n then h.normalizedDegreeScore (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨hLower, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.normalizedDegreeScore (y.step a))]
    by_cases hBounds2 : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos hBounds2]
    · rw [if_neg hBounds2]
      rw [Finset.mem_Ioc] at hBounds2
      rcases not_and_or.1 hBounds2 with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have hRLeCeil : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti hRLeCeil)
        rw [this, h1]
  rw [show h.negativeDegreeIntegral y = -∫ a, h.normalizedDegreeScore (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hStepSum)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end ZeroEstimates.Field.ReductionErrorBounds
