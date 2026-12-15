/- Reading edition
Derives a branch estimate from a jet-index hypothesis and two auxiliary inputs. The proof
starts by noting that powers of the infimum of valuation distances to the base points are
nonnegative.
-/

import P.SurfaceInequalities.R.ResidueValueAtPlace

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData

open Module ValuedFunctionFields IntermediateField HasDefinableGraph HasBoundedFibers Filter Coordinates4 Val
open scoped Classical NNReal

theorem branch_estimate_of_jet_index : EvaluationSupStep := by
  intro _ _ hAux k K _ _ _ _ X s b hb L w M Q r f hw _ hQ _ v
  have h0 (ξ : k) : 0 ≤ (⨅ l, v (ξ - b l)) ^ w := pow_nonneg (Real.iInf_nonneg fun _ => v.nonneg _) w
  have h1 := ((hAux k _ r (evaluationMatrix3 Q f)).2 v (wt v b (fun j => (Q j).val X.x) w) fun j => h0 _).2.1
  have h2 : 0 ≤ weightedMaxMinor v (evaluationMatrix3 Q f) (wt v b (fun j => (Q j).val X.x) w) :=
    Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => h0 _)
  have h3 (Q' : {Q : Fin r → Place5 k K // ∀ j, EnumeratesPlacesWithValues X b L (Q j)}) :
      weightedEvaluationDet v X b w f Q'.1 ≤ weightedMaxMinor v (evaluationMatrix3 Q f) (wt v b (fun j => (Q j).val X.x) w) := by
    obtain ⟨Q', hQ'⟩ := Q'
    by_cases h : ∀ j, (Q' j).val X.x ∉ Set.range b
    · choose σ hσ using fun j => (hQ.ge ⟨(hQ' j).1, h j, (hQ' j).2⟩ : Q' j ∈ Set.range Q)
      obtain rfl : Q' = fun j => Q (σ j) := funext fun j => (hσ j).symm
      exact h1 σ
    · obtain ⟨j, l, hl⟩ : ∃ j l, b l = (Q' j).val X.x := by simpa using h
      have : ⨅ l, v ((Q' j).val X.x - b l) = 0 := le_antisymm
        (ciInf_le_of_le (Finite.bddBelow_range _) l (by simp [hl])) (Real.iInf_nonneg fun _ => v.nonneg _)
      rw [weightedEvaluationDet, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [this, zero_pow hw.ne']), mul_zero]
      exact h2
  refine le_antisymm (Real.iSup_le h3 h2) (Real.iSup_le (fun σ => ?_)
    (Real.iSup_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => h0 _)))
  have h4 (j) : Q j ∈ progressionPlaces X b L := hQ.le ⟨j, rfl⟩
  exact le_ciSup_of_le ⟨_, Set.forall_mem_range.mpr h3⟩ ⟨fun j => Q (σ j), fun j => ⟨(h4 _).1, (h4 _).2.2⟩⟩ le_rfl

end ArithmeticCore.BogomolovMiyaokaYauTheory.CyclicGraphData
