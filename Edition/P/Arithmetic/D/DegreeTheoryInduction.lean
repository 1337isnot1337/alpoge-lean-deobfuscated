/- Reading edition
Proves the upper dimension bound by induction from cut bounds and prescribed valuations,
then assembles the degree theory yielding a symmetric submodular intersection index.
-/

import P.Arithmetic.A.AlgebraicIndependenceExtensionLemmas

noncomputable section

namespace ArithmeticCore.CurveModuli.ResidueCriterionForApproximation

open ValuedFunctionFields IntermediateField Module Set
open scoped NNReal

theorem upper_bound_induction : UpperInductionStep := by
  intro hP
  refine ⟨?_, fun m hC F M E _ _ _ _ _ _ _ ι a s W hW hF => ?_⟩
  · rintro F M E _ _ _ _ _ _ _ ι a s W - hF n e ⟨f, -, hl⟩
    have h := hF.fin
    rw [Nat.choose_zero_right, mul_one, indexWeight]
    rw [range_eq_empty, adjoin_empty] at h ⊢
    have : FiniteDimensional F E := .trans F (⊥ : IntermediateField F E) E
    simpa using (hl.map' (IsScalarTower.toAlgHom F M E).toLinearMap
      (LinearMap.ker_eq_bot.2 (algebraMap M E).injective)).fintype_card_le_finrank
  have hc : (Fin.cons s fun _ => s : Fin (m + 1) → Finset ι) = fun _ => s := funext (Fin.cases rfl fun _ => rfl)
  have hCApplied := hC F M E ι a s s W hW
  rw [hc] at hCApplied
  have halg : ∀ z : M, z ∈ boundedSections F 0 → IsAlgebraic F z := fun z hz => by_contra fun hn => by
    obtain ⟨v, hvProp, h2⟩ := hP F M Unit (fun _ => z) (fun _ => 2) (algebraicIndependent_unique_type_iff.2 hn) (by simp)
    have := hz v hvProp
    rw [h2 ()] at this
    norm_num at this
  have h0 : HasDimAtMost F (boundedSections F (0 - logSize a s)) 0 := by
    rintro (_ | e) ⟨f, hf, hl⟩
    · rfl
    obtain ⟨h1, h2⟩ := (boundedSections.mem_sub_logSize_iff a s).1 (hf 0)
    refine ((algebraic_independent_over_disjoint_adjoin hF.free (range .inl) .inr Sum.inr_injective (by simp)).transcendental 0 ?_).elim
    refine mem_algebraicClosure_iff.1 (sum_mem fun i hi => ?_)
    refine mem_algebraicClosure_iff.2 (.mul ?_ (.tower_top _ (.algebraMap (R := F) ?_)))
    · exact is_algebraic_of_mem_intermediate_field (subset_adjoin _ _ ⟨.inl (0, i), mem_range_self _, rfl⟩)
    simpa [hl.ne_zero 0] using (halg _ h1).inv.mul (halg _ (h2 i hi))
  intro n
  induction n with
  | zero => simpa using hCApplied hF 0 0 0 (by simp) h0
  | succ n ih =>
    have := hCApplied hF (n + 1) _ _ le_rfl (by rwa [succ_nsmul, add_sub_cancel_right])
    rw [← mul_add, add_comm ((n + (m + 1)).choose _), ← add_assoc, add_right_comm n m, ← Nat.choose_succ_succ'] at this
    exact this

theorem intersection_function_exists_of_inputs : IntersectionFunctionExistenceReduction := by
  intro hC hU hL hI hS hPExists hO F M _ _ _ _ r x hx
  obtain ⟨E, _, _, W, hW⟩ := (hL M (Fin (r + 1) × M)).1
  let _ : Algebra F E := ((algebraMap M E).comp (algebraMap F M)).toAlgebra
  have : IsScalarTower F M E := .of_algebraMap_eq fun _ => rfl
  have hu : ∀ m, UpperDimBound m := fun m => m.rec hU.1 fun m h => hU.2 m (hC m h)
  have hf := fun A => hI F M E _ x W A hx hW
  exact ⟨fun A => indexWeight F (point2 W id A), fun σ A => hS F M E M _ W id A σ hW, fun A h => (hf A h).degree_pos2,
    fun A h => hO F M E ‹_› r x W A hx hW h, fun A h => hu _ F M E M id A W hW.free (hf _ fun _ => h),
    fun A B h h' => hC r (hu r) F M E M id B A W hW.free (hf _ (Fin.cases h' fun _ => h)),
    fun A h => hPExists F M E _ W A hW h (hf _ fun _ => h)⟩

end ArithmeticCore.CurveModuli.ResidueCriterionForApproximation
