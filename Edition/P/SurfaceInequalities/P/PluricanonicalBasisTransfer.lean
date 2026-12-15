/- Reading edition
Shows a trivial limit place family is eventually distinct from every specialized place,
and uses this with genus and dimension transfer to carry pluricanonical bases along
limits.
-/

import P.SurfaceInequalities.U.UltraproductTransferInterface

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers

open Module ValuedFunctionFields Filter

namespace BasisTransfer

theorem eventually_ne_specialization_of_trivial {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IsCurveFunctionField k₀ F₀]
    [∀ i, IsCurveFunctionField k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, Place5 k₀ F₀ → Place5 k (F i)} (L : FunctionFieldInputs) (hCompat70 : PlaceSpecialization2 U φ Φ sp)
    {Q : ∀ i, Place5 k (F i)} (hQ : IsEventuallyRegular U Φ Q) (P : Place5 k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.OrderAtLeast3 0 f := fun h => hf ((L.hMemIff k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, hCompat70.ge P 0 f] with i h1 h2 h3
  rw [h3, L.hMemIff k (F i)] at h1
  exact hf' (h2.mp h1)

end BasisTransfer

open BasisTransfer in
theorem basis_transfer_step : PrimalityReduction := by
  intro L hIndependence hClassFormBounds hExistence I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hRank X₀ X sp hx hCompat70 w
  obtain ⟨hK, hFieldAux9, hg⟩ := hClassFormBounds I U k₀ F₀ k F φ Φ hRank X₀ X sp hx hCompat70
  have hNonempty : ∀ i, Nonempty (Place5 k (F i)) := fun i =>
    have := L.liftExt k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : Place5 k₀ F₀, P.OrderAtLeast3 (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.spaceMono k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, Place5 k (F i),
        ∀ᶠ i in U, (Q i).OrderAtLeast3 (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases hCompat70.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => eventually_ne_specialization_of_trivial L hCompat70 hQ P
        filter_upwards [hS, hFieldAux9, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.hMemIff k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, hCompat70.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [eventually_forall_of_forall_choice U (fun i (Q : Place5 k (F i)) =>
    Q.OrderAtLeast3 (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.spaceMono k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, hSpan⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [IsCurveFunctionField k K'] (Y : Frame k K'),
      genus2 k K' = genus2 k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y hDegEq
    obtain ⟨-, h1, h2⟩ := hExistence k K' Y w (hDegEq ▸ hg2)
    obtain ⟨-, hExistAux, hMemLp⟩ := hExistence k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, hExistAux this, hDegEq]
    · rw [h2 h, hMemLp h, hDegEq]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← hSpan, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [hIndependence I U k₀ F₀ k F φ Φ hRank r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (hSpan ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (hExistence k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HasBoundedFibers
