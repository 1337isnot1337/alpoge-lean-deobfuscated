/- Reading edition
Proves the residue sum relations, showing that weighted residues sum to zero and that
place sums at other points equal the corresponding partial fraction expression.
-/

import P.AdditionalResults.D.DualInternalImportBarrel
import P.SurfaceInequalities.R.ResidueDivisionByLinear

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields ResidueDivisionByLinear
open scoped Classical

theorem residue_sum_proof : ResidueSumStep := by
  intro hC hO
  unfold ResidueSumRelations ForAllCoveredFrames
  intro k K _ _ _ _ X s b hb η hη
  obtain ⟨exceptSet, -, -, hfin, hSumEq⟩ := hO k K X s b hb
  let F : k → Finset (Place5 k K) := fun c => (hfin c).toFinset
  have hmem : ∀ c P, P ∈ F c ↔ P ∈ placesAbove2 X c := fun c P => (hfin c).mem_toFinset
  have hrs : ∀ c (f : K), (∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), X.residue4 y f) =
      ∑ P ∈ F c, X.residue4 P f := fun c f => finsum_mem_eq_finite_toFinset_sum (fun y => X.residue4 y f) (hfin c)
  have hValSumEq : ∀ i, fiberResidueSum X (b i) η = ∑ P ∈ F (b i), X.residue4 P η := fun i => hrs (b i) η
  have hdisj : ∀ i j, i ≠ j → Disjoint (F (b i)) (F (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro P hi hj
    rw [hmem] at hi hj
    exact hij (hb.inj ((((hSumEq P).2 _ hi).2.1).symm.trans ((hSumEq P).2 _ hj).2.1))
  let U : Finset (Place5 k K) := Finset.univ.biUnion fun i => F (b i)
  have hU : ∀ f : K, ∑ P ∈ U, X.residue4 P f = ∑ i, ∑ P ∈ F (b i), X.residue4 P f :=
    fun f => Finset.sum_biUnion fun i _ j _ hij => hdisj i j hij
  have hNotMemSupport : ∀ P, P ∉ U → ∀ i, P ∉ placesAbove2 X (b i) := fun P hP i hi =>
    hP (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (hmem _ _).mpr hi⟩)
  refine ⟨?_, ?_⟩
  · have h0 := residue_sum_finset_eq_zero hC X η U fun P hP => residue_eq_zero_off_marked_fibers X b hC hO hb hη P (hNotMemSupport P hP)
    rw [hU] at h0
    rw [Finset.sum_congr rfl fun i _ => hValSumEq i]
    exact h0
  · intro c hc
    have hcF : ∀ i, Disjoint (F c) (F (b i)) := by
      intro i
      rw [Finset.disjoint_left]
      intro P h1 h2
      rw [hmem] at h1 h2
      exact hc ⟨i, (((hSumEq P).2 _ h2).2.1).symm.trans ((hSumEq P).2 _ h1).2.1⟩
    have hdU : Disjoint (F c) U := by
      rw [Finset.disjoint_biUnion_right]
      exact fun i _ => hcF i
    have h0 := residue_sum_finset_eq_zero hC X (η / (X.x - algebraMap k K c)) (F c ∪ U) fun P hP => by
      rw [Finset.mem_union, not_or] at hP
      exact residue_div_linear_eq_zero X b hC hO hb hη c P (fun h => hP.1 ((hmem _ _).mpr h)) (hNotMemSupport P hP.2)
    rw [Finset.sum_union hdU, hU] at h0
    have h1 : ∑ P ∈ F c, X.residue4 P (η / (X.x - algebraMap k K c)) = ∑ P ∈ F c, P.val η :=
      Finset.sum_congr rfl fun P hP => residue_div_linear_at_new_point X b hC hO hb hη c hc P ((hmem _ _).mp hP)
    have h2 : ∀ i, ∑ P ∈ F (b i), X.residue4 P (η / (X.x - algebraMap k K c)) =
        fiberResidueSum X (b i) η / (b i - c) := by
      intro i
      rw [hValSumEq i, Finset.sum_div]
      exact Finset.sum_congr rfl fun P hP =>
        residue_div_linear_at_branch X b hC hO hb hη c i (fun h => hc ⟨i, h.symm⟩) P ((hmem _ _).mp hP)
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i] at h0
    have hFinsumEq : (∑ᶠ (y : Place5 k K) (_ : y.OrderAtLeast3 1 (X.x - algebraMap k K c)), y.val η) =
        ∑ P ∈ F c, P.val η := finsum_mem_eq_finite_toFinset_sum (fun y : Place5 k K => y.val η) (hfin c)
    have hneg : ∀ i, fiberResidueSum X (b i) η / (c - b i) = -(fiberResidueSum X (b i) η / (b i - c)) := fun i => by
      rw [← neg_sub, div_neg]
    rw [hFinsumEq, Finset.sum_congr rfl fun i _ => hneg i, Finset.sum_neg_distrib]
    linear_combination h0

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
