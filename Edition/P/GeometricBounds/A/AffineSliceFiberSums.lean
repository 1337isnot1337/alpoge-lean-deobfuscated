/- Reading edition
Identifies fibers of affine slices with fibers over graph points and factors the constant
quadratic weight out of each fiber sum.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace slice_estimate_of_fiber_sums

theorem slice_fiber_eq {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1))
    (z : ComplexVec n) :
    (U.slice a).stableLead z = U.stableLead (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z) := by
  ext x
  simp only [BranchedDomain.stableLead, BranchedDomain.slice, mem_inter_iff, mem_ofPred_eq, mem_preimage,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, h0⟩, rfl⟩
    refine ⟨hx, ?_⟩
    simp only [Fin.tail]
    rw [← h0]
    exact (Fin.cons_self_tail (U.p x)).symm
  · rintro ⟨hx, hp⟩
    refine ⟨⟨hx, ?_⟩, ?_⟩
    · rw [hp]; simp
    · rw [hp]; exact Fin.tail_cons _ _

theorem weighted_slice_fiber_sum_eq {X : Type} {n : ℕ} (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1))
    (g : X → ℝ≥0∞) (z : ComplexVec n) :
    ∑' x : (U.slice a).stableLead z, g x * ENNReal.ofReal (1 + normSq2 ((U.slice a).p x)) =
      (∑' x : U.stableLead (Fin.cons (a 0 + ∑ i, a (Fin.succ i) * z i) z), g x) *
        ENNReal.ofReal (1 + normSq2 z) := by
  have h1 : ∑' x : (U.slice a).stableLead z, g x * ENNReal.ofReal (1 + normSq2 ((U.slice a).p x)) =
      ∑' x : (U.slice a).stableLead z, g x * ENNReal.ofReal (1 + normSq2 z) := by
    refine tsum_congr fun x => ?_
    have hx : (U.slice a).p x = z := x.2.2
    rw [hx]
  rw [h1, slice_fiber_eq, ENNReal.tsum_mul_right]

end slice_estimate_of_fiber_sums

theorem slice_estimate_of_fiber_sums : SliceMassImplication := by
  intro hL hC n X _ U g hU hg hm
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hmeas⟩ := (hL.mass (n + 1) X U hU).1.2.2.2
  have hgm : Measurable (U.Ω.domRestrict g) :=
    (continuousOn_iff_continuous_domRestrict.1 hg).measurable
  have hG : Measurable fun ξ => ∑' x : U.stableLead ξ, g x := (hmeas g hgm).1
  filter_upwards [hC n (fun ξ => ∑' x : U.stableLead ξ, g x) hG hm] with a ha
  show ∫⁻ z, ∑' x : (U.slice a).stableLead z,
    g x * ENNReal.ofReal (1 + normSq2 ((U.slice a).p x)) < ⊤
  exact lt_of_eq_of_lt (lintegral_congr fun z => slice_estimate_of_fiber_sums.weighted_slice_fiber_sum_eq U a g z) ha

end ArithmeticCore.MilnorWood2.Count2
