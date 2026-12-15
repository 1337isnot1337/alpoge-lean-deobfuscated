/- Reading edition
Proves that for log ratios of sup sizes, the sum over places of a number field equals its
degree times the difference of normalized heights, with finite support.
-/

import P.SurfaceInequalities.H.HeightTheoryStatementsBundle

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph

open Filter Module Coordinates4
open scoped Classical

theorem totals_reduction_holds : productFormulaTotalsReduction := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, htEvent⟩ := hT
  filter_upwards [eventually_of_eventuallyRingHom hφ hf, hφ.eventually_ne_zero2 hs0, hφ.eventually_ne_zero2 htEvent] with i hi hsi hti
  intro E _ _ _ T' hUnionMem
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => hUnionMem x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => hUnionMem x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨Qbar, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v hvSupport => ?_
    rw [Function.mem_support, hi] at hvSupport
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) hvSupport
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue Qbar ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.total_layout_size_le (fun v => g v - h v) = T'.total_layout_size_le g - T'.total_layout_size_le h := by
      intro g h hg hh
      simp only [Ext.total_layout_size_le, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [finsetHeight]
    ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasDefinableGraph
