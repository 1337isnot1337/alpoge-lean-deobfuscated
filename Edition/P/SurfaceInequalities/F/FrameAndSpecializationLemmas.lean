/- Reading edition
Collects basic lemmas on frames and weights, and shows that evaluation matrices,
coordinates and point ranges are eventually preserved along families of ring
homomorphisms.
-/

import P.SurfaceInequalities.P.ProofPlanStatementsForCurveBounds
import P.SurfaceInequalities.W.WeightSetsBoxesAndHeightBounds

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem frame_coordinate_ne_algebraMap {k K : Type} [Field k] [Field K] [Algebra k K] (X : Frame k K) (c : k) :
    X.x ≠ algebraMap k K c := fun h => by
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

theorem mem_weights_bounds {n₀ n₁ w : ℕ} (h₀ : 2 ≤ n₀) (h₁ : 2 ≤ n₁) (hw : w ∈ auxiliaryWeights n₀ n₁) :
    2 ≤ w ∧ w ≤ 2 * n₀ + n₁ + 1 := by
  simp only [auxiliaryWeights, Finset.mem_insert, Finset.mem_singleton] at hw
  omega

theorem IsEvaluationBound.mono {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {s w w' L : ℕ} (h : IsEvaluationBound X s w L)
    (hw : w' ≤ w) : IsEvaluationBound X s w' L := by
  have : s * w' * indexWeight X ≤ s * w * indexWeight X := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw)
  unfold IsEvaluationBound at *
  omega

theorem IsSectionBasis.mem_of_inputs {k K : Type} [Field k] [Field K] [Algebra k K] {X : Frame k K} {w r : ℕ} {f : Fin r → K}
    (h : IsSectionBasis X w f) (i : Fin r) : f i ∈ X.R w 0 := h.2 ▸ Submodule.subset_span ⟨i, rfl⟩

theorem exists_section_bases_of_genus_ge_two (sp : HasBoundedFibers.BoxEstimates) {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (X : Frame k K)
    {g : ℕ} (hg : genus2 k K = g) (h2 : 2 ≤ g) :
    (∃ f : Fin g → K, IsSectionBasis X 1 f) ∧ ∀ w ≥ 2, ∃ f : Fin (dim g w) → K, IsSectionBasis X w f := by
  subst hg
  have aux (w r : ℕ) (h : finrank k (X.R w 0) = r) : ∃ f : Fin r → K, IsSectionBasis X w f := by
    have := (sp.dim k K X w h2).1
    let e := finBasisOfFinrankEq k (X.R w 0) h
    refine ⟨fun i => e i, e.linearIndependent.map' (X.R w 0).subtype (Submodule.ker_subtype _), ?_⟩
    have := congrArg (Submodule.map (X.R w 0).subtype) e.span_eq
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top] at this
  exact ⟨aux 1 _ ((sp.dim k K X 1 h2).2.1 rfl), fun w hw => aux w _ ((sp.dim k K X w h2).2.2 hw)⟩

variable {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀] [Algebra k₀ F₀]
  [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
  {σ : ∀ i, Place5 k₀ F₀ → Place5 k (F i)} {X₀ : Frame k₀ F₀} {X : ∀ i, Frame k (F i)}

theorem eventually_extension_map (hσ : PlaceSpecialization2 U φ Φ σ) {r M : ℕ} (Q : Fin M → Place5 k₀ F₀) (f : Fin r → F₀) :
    ∀ᶠ i in U, evaluationMatrix3 (fun j => σ i (Q j)) (fun j => Φ i (f j)) = (evaluationMatrix3 Q f).map (φ i) := by
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr fun j => hσ.val (Q j) (f a)] with i h
  ext a j
  exact h a j

theorem eventually_eval_coordinate_map (hσ : PlaceSpecialization2 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) {M : ℕ} (Q : Fin M → Place5 k₀ F₀) :
    ∀ᶠ i in U, (fun j => (σ i (Q j)).val (X i).x) = fun j => φ i ((Q j).val X₀.x) := by
  filter_upwards [eventually_all.mpr fun j => hσ.val (Q j) X₀.x, hX] with i h1 h2
  rw [h2]
  exact funext h1

theorem eventually_map_ite_one_zero (h : EventuallyRingHom2 (U : Filter I) (B := fun _ => k) φ) :
    ∀ᶠ i in U, ∀ (p : Prop) [Decidable p], φ i (if p then 1 else 0) = if p then 1 else 0 := by
  filter_upwards [h.one, h.eventually_map_zero2] with i h1 h2 p _
  split_ifs
  exacts [h1, h2]

theorem eventually_natCast_not_mem_range_iff (h : EventuallyRingHom2 (U : Filter I) (B := fun _ => k) φ) {s : ℕ} (b : Fin s → k₀) (n : ℕ) :
    ∀ᶠ i in U, ((n : k) ∉ Set.range fun j => φ i (b j)) ↔ (n : k₀) ∉ Set.range b := by
  filter_upwards [h.natCast n, eventually_all.mpr fun j => h.eventually_eq_iff (b j) n] with i h1 h2
  rw [← h1]
  exact not_congr (exists_congr h2)

theorem eventually_map_shifted_inv_sub (hl : EventuallyGeneratingHom U φ Φ) (z : F₀) (l l' : ℕ) : ∀ᶠ i in U, Φ i (l' + (z - l)⁻¹) = l' + (Φ i z - l)⁻¹ := by
  filter_upwards [hl.hom.add l' (z - l)⁻¹, hl.hom.inv2 (z - l), hl.hom.sub2 z l, hl.hom.natCast l, hl.hom.natCast l']
    with i h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5]

variable [IsCurveFunctionField k₀ F₀] [∀ i, IsCurveFunctionField k (F i)]

theorem eventually_index_weight_eq (sp : HasBoundedFibers.BoxEstimates) (hl : EventuallyGeneratingHom U φ Φ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x) :
    ∀ᶠ i in U, indexWeight (X i) = indexWeight X₀ := by
  filter_upwards [sp.degree I U k₀ F₀ k F φ Φ hl X₀.x (frame_coordinate_ne_algebraMap X₀), hX] with i h1 h2
  rw [indexWeight, h2]
  exact h1.2

theorem eventually_range_points_eq (sp : HasBoundedFibers.BoxEstimates) (hl : EventuallyGeneratingHom U φ Φ) (hσ : PlaceSpecialization2 U φ Φ σ) (hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x)
    {s M L : ℕ} {b : Fin s → k₀} {Q : Fin M → Place5 k₀ F₀} (h : Set.range Q = progressionPlaces X₀ b L) :
    ∀ᶠ i in U, (Set.range fun j => σ i (Q j)) = progressionPlaces (X i) (fun j => φ i (b j)) L := by
  filter_upwards [((sp.bounds10 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2 s b L).2] with i hi
  rw [hi, ← h, ← Set.range_comp]
  rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
