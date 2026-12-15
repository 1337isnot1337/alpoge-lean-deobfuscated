/- Reading edition
Assembles a statement about weighted monomials over admissible frames by lifting the
saturated base and combining recorded parameter equivalences into the required conclusion.
-/

import P.Vojta.C.CurveFrameRulesAndAssemblyStatements
import P.SurfaceInequalities.L.LinearConditionsAtAvoidedTriples
import P.SurfaceInequalities.S.SecondInputFromPowerRelation
import P.SurfaceInequalities.G.GermUniquenessOfGenericRoots
import P.SurfaceInequalities.P.PowerRelationConsequence

noncomputable section

namespace ArithmeticCore.Vojta

open Module ValuedFunctionFields IntermediateField Coordinates4 BogomolovMiyaokaYauTheory BogomolovMiyaokaYauTheory.CyclicGraphData BogomolovMiyaokaYauTheory.HasBoundedFibers
open scoped Classical

theorem slopeBound_holds : MainImplication2 := by
  intro o hOAux k K _ _ _ _ z g n₀ n₁ N s
  have re := consequence_of_power_relation o.point_bound_inputs.saturated_of_lift_base o.val.exists_order_set_card_eq_finrank
  have hTermApp := linear_conditions_avoided_triples o.term.augmentedJacobian4 (second_input_of_power_relation o.point_bound_inputs.saturated_of_lift_base o.val.exists_order_set_card_eq_finrank re)
    (germ_uniqueness_generic_roots o.point_bound_inputs.saturated_of_lift_base o.val o.val.growth6 re)
  refine ⟨?_, fun X => ⟨?_, fun b => ?_⟩⟩
  · simp only [Set.ofPred_exists]
    exact Set.countable_iUnion fun j => Set.countable_iUnion fun l => Set.countable_iUnion fun l' =>
      Set.Subsingleton.countable fun X hX Y hY => (hOAux.form k K).ext X Y (hX.trans hY.symm)
  · refine Set.Countable.mono ?_ (Set.countable_univ_pi fun _ : Fin s => (Set.countable_range (Nat.cast : ℕ → k)).union
      (X.K.support.countable_toSet.image fun y => y.val X.x))
    intro b hb i _
    rcases hb i with ⟨n, -, h⟩ | ⟨y, -, h1, h2⟩
    exacts [.inl ⟨n, h.symm⟩, .inr ⟨y, Finsupp.mem_support_iff.mpr h1, h2⟩]
  · refine (Set.countable_iUnion fun J : ∀ w : auxiliaryWeights n₀ n₁, Fin (dim g w) → ℕ × ℕ × ℕ =>
      Set.Subsingleton.countable (s := {f : PointedCurveExistence g n₀ n₁ → K | GoodReductionData X b ∧ ∀ w : auxiliaryWeights n₀ n₁,
        IsSectionBasis X w (fun i => f ⟨w, i⟩) ∧ (∀ j, ((J w j).1 : k) ∉ Set.range b) ∧
          ∀ i j, weightedFiberMoment X z (J w j) (f ⟨w, i⟩) = if i = j then 1 else 0}) ?_).mono ?_
    · rintro f ⟨hb, hf⟩ f' ⟨-, hf'⟩
      funext ⟨w, i⟩
      obtain ⟨h1, h2, h3⟩ := hf w
      have : (Matrix.of fun i j => weightedFiberMoment X z (J w j) (f ⟨w, i⟩)) = 1 := by
        ext i j
        rw [Matrix.of_apply, h3, Matrix.one_apply]
      exact ((hTermApp k K X s b hb z w _ _ h1).2 (J w) h2 (by rw [this]; simp)).2.2 _ (IsSectionBasis.mem_of_inputs h1 i) _
        (IsSectionBasis.mem_of_inputs (hf' w).1 i) fun j => (h3 i j).trans ((hf' w).2.2 i j).symm
    · rintro _ ⟨e, he, rfl⟩
      choose J h1 h2 using fun w : auxiliaryWeights n₀ n₁ => (he.basis w w.2).2
      exact Set.mem_iUnion.mpr ⟨J, he.branch, fun w => ⟨(he.basis w w.2).1, fun j => (h1 w j).2, h2 w⟩⟩

end ArithmeticCore.Vojta
